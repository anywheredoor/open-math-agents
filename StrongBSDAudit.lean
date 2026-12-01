import FormalConjectures.Millennium.BSD

namespace BSD.StrongAudit

/-- Read only the statement of the requested declaration. -/
def requestedTarget : Prop := type_of% @WeierstrassCurve.Affine.NumberField.strongBSD.{0}

/-- The audit traverses the statement even though this proof just returns its input. -/
theorem targetIdentity (h : requestedTarget) : requestedTarget := h

#print axioms EllipticCurveRank.mordell_weil
#print axioms WeierstrassCurve.Affine.Point.regulator
#print axioms WeierstrassCurve.Affine.NumberField.bsdQuotient
#print axioms WeierstrassCurve.Affine.NumberField.StrongBSD
#print axioms requestedTarget
#print axioms targetIdentity

end BSD.StrongAudit
