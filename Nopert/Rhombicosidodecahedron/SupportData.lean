module
public import Nopert.Rhombicosidodecahedron.NeighborData
public import Nopert.Rhombicosidodecahedron.Geometry

@[expose] public section
namespace Icosahedral.RID.Support
open scoped Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def baseNeighbor : Fin 4 → Fin 60 := ![1,2,4,6]

def denominatorData : Array Int := #[1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]
def denominator (j : Fin 60) : Int := denominatorData[j.val]!

def coefficientData : Array (Fin 4 → Golden) := #[
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨3, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
  ![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩],
  ![⟨2, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
  ![⟨2, 0⟩, ⟨3, 1⟩, ⟨3, 1⟩, ⟨0, 0⟩],
  ![⟨2, 0⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
  ![⟨0, 0⟩, ⟨4, 2⟩, ⟨3, 1⟩, ⟨0, 0⟩],
  ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨0, 0⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨0, 0⟩],
  ![⟨2, 0⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨0, 0⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨0, 0⟩],
  ![⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩],
  ![⟨3, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩],
  ![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
  ![⟨0, 0⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨0, 0⟩],
  ![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
  ![⟨0, 0⟩, ⟨3, 1⟩, ⟨3, 1⟩, ⟨0, 0⟩],
  ![⟨3, 1⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨2, 2⟩],
  ![⟨5, 1⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨2, 2⟩],
  ![⟨3, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 2⟩],
  ![⟨3, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 1⟩],
  ![⟨3, 1⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨4, 2⟩],
  ![⟨6, 2⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨4, 2⟩],
  ![⟨2, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨3, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨3, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨6, 2⟩],
  ![⟨7, 3⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨6, 2⟩],
  ![⟨3, 1⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨6, 2⟩],
  ![⟨7, 3⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨6, 2⟩],
  ![⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨3, 1⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩],
  ![⟨5, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨5, 3⟩],
  ![⟨7, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨5, 3⟩],
  ![⟨5, 1⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨5, 3⟩],
  ![⟨7, 3⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨5, 3⟩],
  ![⟨6, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨7, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨4, 2⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨9, 3⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨6, 2⟩, ⟨4, 2⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨7, 3⟩, ⟨4, 2⟩, ⟨0, 0⟩, ⟨7, 3⟩],
  ![⟨3, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 2⟩],
  ![⟨9, 3⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨6, 4⟩],
  ![⟨6, 2⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨6, 4⟩],
  ![⟨9, 3⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨6, 4⟩],
  ![⟨7, 3⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨9, 3⟩],
  ![⟨7, 3⟩, ⟨4, 2⟩, ⟨0, 0⟩, ⟨9, 3⟩],
  ![⟨7, 3⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨8, 4⟩],
  ![⟨9, 3⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨8, 4⟩],
  ![⟨7, 3⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨8, 4⟩],
  ![⟨9, 3⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨8, 4⟩]]
def coefficient (j : Fin 60) (k : Fin 4) : Golden := coefficientData[j.val]! k
def packedFrames : Nat := 2159864912406341599822736734518908810021111230388071080427465434367345993658813374464430736590804254509506944
def frameNat (j : Nat) : Nat := (packedFrames >>> (6*j)) &&& 63

theorem frame_lt : ∀ j : Fin 60, frameNat j.val < 60 := by decide +kernel
def frame (j : Fin 60) : Fin 60 := ⟨frameNat j.val, frame_lt j⟩
theorem neighbor_lt : ∀ (j : Fin 60) (k : Fin 4), neighbor j.val k.val < 60 := by decide +kernel
def adjacent (j : Fin 60) (k : Fin 4) : Fin 60 := ⟨neighbor j.val k.val, neighbor_lt j k⟩

theorem cone_identity : ∀ (j : Fin 60) (i : Fin 3),
    (denominator j : Golden) * (vZ 0 i - vZ j i) =
      ∑ k : Fin 4, coefficient j k * (vZ 0 i - vZ (baseNeighbor k) i) := by decide +kernel

theorem denominator_pos : ∀ j : Fin 60, 0 < denominator j := by decide +kernel
theorem coefficient_nonneg : ∀ (j : Fin 60) (k : Fin 4), Golden.nonneg (coefficient j k) = true := by decide +kernel

theorem frame_zero : ∀ j : Fin 60, actionIndex (frame j) 0 = j := by decide +kernel
theorem frame_neighbor : ∀ (j : Fin 60) (k : Fin 4),
    actionIndex (frame j) (baseNeighbor k) = adjacent j k := by decide +kernel

end Icosahedral.RID.Support
end
