from cmath import exp as complex_exp
from math import exp, sqrt


def radial_inverse_samples(log_radii, source, frequency):
    """Evaluate the harmonic free inverse with two-point Gauss quadrature per cell."""
    samples = [0j] * len(log_radii)
    spatial_rate = 0.5 + 2j * frequency
    for j in range(len(log_radii) - 2, -1, -1):
        left, right = log_radii[j:j + 2]
        width = right - left
        assert width > 0
        left_radius_squared = exp(2 * left)

        def transfer(q):
            return complex_exp(spatial_rate * (left - q) + left_radius_squared - exp(2 * q))

        midpoint = (left + right) / 2
        offset = width / (2 * sqrt(3))
        integral = width * sum(transfer(q) * exp(q) * source(q) for q in (midpoint - offset, midpoint + offset))
        samples[j] = transfer(right) * samples[j + 1] + integral
    return samples


def analytic_example(frequency, decay, phase):
    def velocity(q):
        return complex_exp((decay + 1j * phase) * q - exp(2 * q))

    def source(q):
        factor = 0.25 - decay / 2 + 1j * (frequency - phase / 2) + 2 * exp(2 * q)
        return factor * exp(-q) * velocity(q)

    return velocity, source


if __name__ == "__main__":
    nodes = [-12 + i / 400 for i in range(6001)]
    for frequency, decay, phase in ((0, 0.5, 0), (17.5, 0.5, 35), (131.3, 1.5, 264.6)):
        exact, source = analytic_example(frequency, decay, phase)
        values = radial_inverse_samples(nodes, source, frequency)
        error = max(abs(value - exact(q)) for value, q in zip(values, nodes))
        assert error < 1e-9
        print("harmonic", frequency, "maximum sampled error", error)
