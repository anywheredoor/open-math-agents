import AffineDirectedGapPath

namespace CollatzResearch

def directRisingGap : DirectedLabelGap := ⟨18, 2, 3, 20⟩

def directRisingCap (modulus residue : Nat) : AffineBranch :=
  scaledAffineBranch 229 (6 * modulus, 6 * residue + 3)

structure DirectRisingRoute where
  modulus : Nat
  residue : Nat
  divides : modulus ∣ 432
  path : GapPathCertificate directRisingGap (directRisingCap modulus residue)
    (6 * modulus, 6 * residue + 4) (6 * modulus, 6 * residue + 3)

end CollatzResearch
