import CongruentCyclotomicJet
import OrdinaryPacket234446

namespace BSD.CongruentMixedCyclotomic57715

open BSD.CongruentCyclotomicJet
open BSD.OrdinaryPacket234446 (circularProduct residuePacket)

set_option maxRecDepth 1200 in
theorem twentyNine_packet_inverse_mod_thirteen :
    ∀ x : ZMod 29,
      circularProduct (residuePacket 13 29 rawBucket29)
        (residuePacket 13 29
          ![9, 9, 12, 1, 1, 6, 5, 5, 6, 1, 1, 12, 9, 9, 0, 7, 4, 5, 12, 7,
            9, 9, 9, 7, 12, 5, 4, 7, 0]) x =
        (4 : ZMod 13) + (if x = 0 then 1 else 0) := by
  decide

theorem thirteen_packet_inverse_mod_twentyNine :
    ∀ x : ZMod 13,
      circularProduct (residuePacket 29 13 rawBucket)
        (residuePacket 29 13 ![21, 21, 0, 28, 11, 24, 12, 28, 12, 24, 11, 28, 0]) x =
        (20 : ZMod 29) + (if x = 0 then 1 else 0) := by
  decide

theorem cross_frobenius_and_euler_residues :
    (13 : ZMod 841) ^ 28 = 697 ∧ (29 : ZMod 169) ^ 12 = 40 ∧
      (7 : ZMod 13) ^ 29 = 11 ∧ (19 : ZMod 29) ^ 13 = 3 := by
  decide

private def controlAtThirteen : Fin 13 → ℤ :=
  ![-32, 96, 16, 16, 96, -32, -56, -8, 0, -32, 0, -8, -56]

private def controlAtTwentyNine : Fin 29 → ℤ :=
  ![288, 160, 160, 160, 160, 288, -160, -32, -128, -64, -256, 96, 96, 128,
    -256, 192, -96, -256, -96, 192, -256, 128, 96, 96, -256, -64, -128, -32, -160]

set_option maxRecDepth 1200 in
theorem rank_two_control_cross_inverses :
    (∀ x : ZMod 29,
      circularProduct (residuePacket 13 29 controlAtTwentyNine)
        (residuePacket 13 29
          ![6, 0, 8, 0, 10, 7, 0, 3, 7, 12, 4, 5, 8, 5, 4, 12, 7, 3, 0, 7, 10, 0,
            8, 0, 6, 0, 11, 11, 0]) x =
        (4 : ZMod 13) + (if x = 0 then 1 else 0)) ∧
    (∀ x : ZMod 13,
      circularProduct (residuePacket 29 13 controlAtThirteen)
        (residuePacket 29 13 ![10, 9, 19, 7, 7, 7, 19, 9, 10, 0, 17, 17, 0]) x =
        (20 : ZMod 29) + (if x = 0 then 1 else 0)) := by
  decide

end BSD.CongruentMixedCyclotomic57715

#print axioms BSD.CongruentMixedCyclotomic57715.twentyNine_packet_inverse_mod_thirteen
#print axioms BSD.CongruentMixedCyclotomic57715.thirteen_packet_inverse_mod_twentyNine
#print axioms BSD.CongruentMixedCyclotomic57715.cross_frobenius_and_euler_residues
#print axioms BSD.CongruentMixedCyclotomic57715.rank_two_control_cross_inverses
