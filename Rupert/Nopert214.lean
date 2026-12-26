module

public import Rupert.RationalShadow

@[expose] public section

/- Tom7's "nopert" #214 (https://tom7.org/ruperts/) is Rupert after all.

   The vertices below are the twenty published STL coordinates, read as
   exact rationals.  The polyhedron is (up to the printed precision) the
   orbit of its first four vertices under rotation by 72° about the z
   axis.  Its Rupert passage is astronomically tight: the inner shadow
   clears the outer shadow boundary by about 1.8e-8, tight enough to elude
   tom7's stochastic search.

   The witness pose was found by following a failing formal *non*-Rupert
   proof attempt (in the Noperthedron project) to the exact spot where
   its local certificate margins crossed zero. -/

namespace Nopert214

export RationalShadow (realPoint realQuat)
open RationalShadow

def verticesQ : Fin 20 → Fin 3 → ℚ :=
  ![
    ![0.5542570167628148, 0.13498214234883502, 0.5670539264866502],
    ![0.839503072954794, 0.4526456900329921, 0.3005768949769993],
    ![0.7619849874129984, 0.5429603653859462, -0.04074876955046458],
    ![0.591853727475924, 0.13110932665305655, -0.7653829489805983],
    ![0.04289919136693016, 0.5688415234175154, 0.5670539264866502],
    ![-0.17107091670577093, 0.9382900786342319, 0.3005768949769993],
    ![-0.2809196830211049, 0.8924747677745009, -0.04074876955046458],
    ![0.05820048051375984, 0.6034013542664042, -0.7653829489805983],
    ![-0.5277438584081657, 0.2165812533354586, 0.5670539264866502],
    ![-0.9452307139655625, 0.1272494698697746, 0.3005768949769993],
    ![-0.9356028996288878, 0.008619375200364626, -0.04074876955046458],
    ![-0.5558838523568445, 0.2418132191412975, -0.7653829489805983],
    ![-0.36906283321718863, -0.4349869475301504, 0.5670539264866502],
    ![-0.41311379173527674, -0.8596455812043055, 0.3005768949769993],
    ![-0.2973147089225043, -0.8871477009388876, -0.04074876955046458],
    ![-0.40175559506751807, -0.45395256590805566, -0.7653829489805983],
    ![0.29965048349560947, -0.4854179715716587, 0.5670539264866502],
    ![0.6899123494518161, -0.6585396573326932, 0.3005768949769993],
    ![0.7518523041594987, -0.5569068074219243, -0.04074876955046458],
    ![0.3075852394346786, -0.5223713341527026, -0.7653829489805983]]

def inner_quatQ : Quaternion ℚ :=
  ⟨0.513409524171, -0.357274843179, -0.445838043814, -0.640307571101⟩

def inner_offsetQ : Fin 2 → ℚ := ![-0.000068618674499, 0.00004658859372]

def outer_quatQ : Quaternion ℚ :=
  ⟨0.513670889522, -0.357385492934, -0.445478171674, -0.640286674279⟩

def vertices (i : Fin 20) : ℝ³ := realPoint (verticesQ i)
def inner_quat := realQuat inner_quatQ
def outer_quat := realQuat outer_quatQ
def inner_offset : ℝ² := realPoint inner_offsetQ

noncomputable def inner_rot := matrix_of_quat inner_quat
noncomputable def outer_rot := matrix_of_quat outer_quat

lemma inner_rot_so3 : inner_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [inner_quat, realQuat, inner_quatQ, Quaternion.normSq_def]

lemma outer_rot_so3 : outer_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [outer_quat, realQuat, outer_quatQ, Quaternion.normSq_def]

/- The seven triangles form a fan from outer vertex 3. -/
theorem rupert : IsRupert vertices := by
  apply rupert_of_triangles verticesQ inner_offsetQ inner_rot_so3 outer_rot_so3
    [(3, 7, 6), (3, 6, 5), (3, 5, 8), (3, 8, 12), (3, 12, 13), (3, 13, 14), (3, 14, 19)]
  decide +kernel

end Nopert214
