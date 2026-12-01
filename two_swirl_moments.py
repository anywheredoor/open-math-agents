"""Impose two fixed azimuthal momentum tests by a rational swirl change."""

import argparse
from fractions import Fraction as F
from pathlib import Path

from corrected_axisymmetric_seed import Interval
from exact_mean_swirl_balance import report, scalar_pair
from full_profile_residual import ZERO, add, derivative, divergence, multiply, shift, times
from trace_profile_fit import read_checkpoint, write_checkpoint

AMPLITUDE = F('373.637285247')
LENGTH = F('29.4061483939')
INITIAL_ENERGY = Interval(F('.2341856507'), F('.2341856508'))
OLD_DEFECTS = (Interval(F('.311342972'), F('.311342973')),
               Interval(F('.215421986'), F('.215421987')))


def diff(poly, axis):
    return derivative((poly, {}), 0, axis)[0]


def adjoint(test, mean):
    radial, _, vertical = (pair[0] for pair in mean)
    r = diff(test, 'radial')
    z = diff(test, 'vertical')
    divided = shift(test, r_power=-1)
    diffusion = times(-1, add(diff(r, 'radial'), diff(z, 'vertical'), diff(divided, 'radial')))
    drift = times(-LENGTH, add(test, times(F(1, 2), add(shift(r, r_power=1), shift(z, z_power=1)))))
    transport = times(-AMPLITUDE, add(multiply(radial, add(r, times(-1, divided))), multiply(vertical, z)))
    return add(diffusion, drift, transport)


def midpoint(enclosure):
    return (enclosure.low + enclosure.high) / 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    source = Path('rotation-order7-rigid-energy-enstrophy-fit.json')
    modes = read_checkpoint(source)
    mean = modes[0,0]
    swirl = mean[1][0]
    vectors = tuple(adjoint(shift(swirl, exponent=k), mean) for k in (3,4))
    assert all(2*b-r-z >= 7 and r%2 == 1 for vec in vectors for b,r,z in vec)
    print('constructed rational adjoint directions', [len(vec) for vec in vectors], flush=True)
    gram = (scalar_pair(vectors[0],vectors[0]), scalar_pair(vectors[0],vectors[1]),
            scalar_pair(vectors[1],vectors[1]))
    for name,value in zip(('G11','G12','G22'),gram):
        report(name,value,11)
    verified_determinant=gram[0]*gram[2]-gram[1]*gram[1]
    assert verified_determinant.low>0
    a,b,c=map(midpoint,gram)
    first, second=map(midpoint,OLD_DEFECTS)
    determinant=a*c-b*b
    x = F(round(10**12*(-first*c+second*b)/determinant),10**12)
    y = F(round(10**12*(-second*a+first*b)/determinant),10**12)
    change=add(times(x,vectors[0]),times(y,vectors[1]))
    report('first corrected fixed test',OLD_DEFECTS[0]+x*gram[0]+y*gram[1],11)
    report('second corrected fixed test',OLD_DEFECTS[1]+x*gram[1]+y*gram[2],11)
    square=x*x*gram[0]+2*x*y*gram[1]+y*y*gram[2]
    report('unweighted swirl correction squared divided by pi squared',square,10)
    report('new renormalized energy divided by pi squared',INITIAL_ENERGY+2*scalar_pair(swirl,change)+square,10)
    modes[0,0]=(mean[0],(add(swirl,change),{}),mean[2])
    assert divergence(modes[0,0],(0,0),F(6)) == ZERO
    if args.output:
        write_checkpoint(args.output,modes)


if __name__ == '__main__':
    main()
