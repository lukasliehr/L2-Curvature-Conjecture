import Curvature.Regional.Interior.Graph
import Curvature.Regional.Interior.Maximal
import Curvature.Registration.Family.Scalar.Cut
import Curvature.Registration.Family.Caps.Region
import Curvature.Registration.Family.Geometry.Side
import Curvature.Bel.Comparison.Quantities

/-!
# The Bel region of a single registered strip

For `st:fd188-2:interior`, use the original chart on (−1,0] × B_R₂
and the entire earlier graph over B_RU. Its intersection with the
closed region is exactly the cap of the registered strip.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)


def belShape : Bel.Region.Shape where
  W := {z | -1 < z.1 ∧ ‖z.2‖ < F.R₂}
  relative := true
  final := 0
  speed := F.cb
  radius := F.R₁ - F.cb * F.ℓ W.d
  height := I.G.h

theorem bel_open : IsOpen I.belShape.W :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd.norm continuous_const)

theorem bel_O {z : Model} : z ∈ I.belShape.O ↔ z.1 ∈ Ioc (-1:ℝ) 0 ∧ ‖z.2‖ < F.R₂ :=
  ⟨fun h => ⟨⟨h.1.1,h.2 rfl⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,fun _ => h.1.2⟩⟩

theorem bel_sub : I.belShape.O ⊆ SpatialCap.slab :=
  fun _ hz => ⟨Ioc_subset_Icc_self (I.bel_O.mp hz).1,trivial⟩

theorem cut_bel_sub : I.cut.O ⊆ I.belShape.O := by
  intro z hz
  have ht : -(F.C * W.d) ≤ z.1 := hz.2.1
  exact I.bel_O.mpr ⟨⟨by linarith [I.G.length.2],hz.2.2⟩,mem_ball_zero_iff.mp (I.O_ball hz)⟩

theorem bel_omega : I.belShape.omega = I.G.Ω := by
  ext z
  have he : ‖z.2‖ + I.belShape.speed*z.1 ≤ I.belShape.radius ↔ ‖z.2‖ ≤ F.radius W.d z.1 := by
    change ‖z.2‖ + F.cb*z.1 ≤ F.R₁ - F.cb * F.ℓ W.d ↔ _
    unfold FamilyConstants.radius
    constructor <;> intro h <;> linarith
  constructor
  · intro hz
    exact I.G.mem_region.mpr ⟨⟨(I.bel_O.mp hz.1).2,hz.2.1,hz.2.2.1⟩,he.mp hz.2.2.2⟩
  · intro hz
    exact ⟨I.cut_bel_sub (I.Ω_sub hz),hz.2.1.1,hz.2.1.2,he.mpr hz.2.2⟩

theorem bel_initial : I.belShape.initial = I.G.Γ := by
  rw [Bel.Region.Shape.initial,I.bel_omega]
  rfl

theorem side_function : I.belShape.sideFunction = I.G.defining := by
  funext z
  change F.R₁ - F.cb * F.ℓ W.d - ‖z.2‖ - F.cb*z.1 =
    F.R₁ - F.cb * (z.1 + F.ℓ W.d) - ‖z.2‖
  ring

theorem bel_side : I.belShape.side = I.G.side := by
  rw [Bel.Region.Shape.side,I.bel_omega,I.side_function]
  ext z
  exact and_congr_right (fun _ => (sub_eq_zero.trans eq_comm))

theorem bel_timelike {z : Model} (hz : z ∈ I.belShape.O) :
    I.cap.R.coordMetric z (1,0) (1,0) < 0 := by
  have hm := I.bel_sub hz
  change I.cap.R.coordMetric z ScalarRegion.timeAxis ScalarRegion.timeAxis < 0
  rw [I.cap.R.coord_velocity hm,map_smul (I.cap.R.coordMetric z),smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,I.cap.R.coordT_unit hm,mul_neg_one,mul_neg,neg_lt_zero]
  exact mul_self_pos.mpr (lapse_pos (I.cap.R.slab.timelike _)).ne'

def belRegion : Bel.Region where
  toShape := I.belShape
  openW := I.bel_open
  height_smooth := I.G.height_smooth.mono (by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.mpr (I.bel_O.mp hz).2)
  compact := I.bel_omega.symm ▸ I.G.compact
  g := I.cap.R.coordMetric
  T := I.cap.R.coordT
  n := I.cap.R.n ∘ I.cap.R.Y
  metric _ hz := by
    obtain ⟨U,G,hu,hG,he,hv⟩ := I.cap.R.coordMetric_germ (I.bel_sub hz)
    exact ⟨U,G,hu,hG,he.mono (inter_subset_inter_left _ I.bel_sub),hv⟩
  frame z hz := ⟨I.cap.R.coordFrame z,I.cap.R.coordFrame_ortho (I.bel_sub hz)⟩
  time_timelike _ := I.bel_timelike
  smoothT z hz := ScalarRegion.Germ.restrict (I.cap.R.coordT_smooth z (I.bel_sub hz)) I.bel_sub
  smoothn z hz := ScalarRegion.Germ.restrict (I.cap.R.coordN_smooth z (I.bel_sub hz)) I.bel_sub
  lapse _ _ := ⟨lapse_pos (I.cap.R.C.timelike _),
    (I.cap.R.cartan.lapse_le _).trans (by norm_num)⟩
  unit _ hz := I.cap.R.coordT_unit (I.bel_sub hz)
  normal _ hz := I.cap.R.coordT_pair (I.bel_sub hz)
  maximal _ hz := I.cap.R.coord_maximal I.bel_sub (I.belShape.unique I.bel_open) hz
  graph := Regional.GraphAtlas.graph I.cut
  graph_subset := I.ΓU_sub.trans I.cut_bel_sub
  initial_subset := I.bel_initial.le.trans I.G.Γ_sub
  initial_strict _ z hz := by
    have hm := I.bel_initial.le hz
    exact hm.2.trans_lt (I.G.height (I.G.region_subset hm.1).1.le).2
  side_nonzero _ hz := I.G.side_ne (I.bel_side.le hz)
  side_timelike z hz := by
    rw [Bel.Region.sideGradient,I.side_function]
    exact (I.G.gradient_future (I.bel_side.le hz)).1
  side_future z hz := by
    rw [Bel.Region.sideGradient,I.side_function]
    exact (I.G.gradient_future (I.bel_side.le hz)).2

theorem region_omega : I.belRegion.omega = I.G.Ω := I.bel_omega
theorem region_initial : I.belRegion.initial = I.G.Γ := I.bel_initial
theorem bel_normal (z : Model) : I.belRegion.T₀ z = I.G.T₀ z.2 := rfl

end Curvature.Registration.Family.Base
