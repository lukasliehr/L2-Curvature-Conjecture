import Curvature.Registration.Family.Geometry.Basic

/-!
# Compact comparison region and transport between original leaves

The closed lateral sphere is included. Each ball on the cap is
pulled back through the same matching map. No choice of coordinates
on the initial physical leaf changes the recorded transport.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

variable {z : Model} {u : ℝ} {x : X}

include G in
theorem radius_bounds (hu : u ∈ Icc (-(F.ℓ W.d)) 0) :
    (F.R₁ + F.Rin)/2 ≤ F.radius W.d u ∧ F.radius W.d u ≤ F.R₁ := by
  refine ⟨G.terminal_radius.trans ?_,?_⟩
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left hu.2 _) F.cb_pos.le) _
  · exact sub_le_self _ (mul_nonneg F.cb_pos.le (neg_le_iff_add_nonneg.mp hu.1))

theorem region_subset : G.Ω ⊆ G.domain := by
  intro z hz
  have hr := G.radius_bounds (u := z.1) ⟨hz.1,hz.2.1.2⟩
  exact ⟨(hz.2.2.trans hr.2).trans_lt F.R₁_lt,hz.2.1⟩

theorem mem_region :
    z ∈ G.Ω ↔ z ∈ G.domain ∧ ‖z.2‖ ≤ F.radius W.d z.1 := by
  refine ⟨fun hz => ⟨G.region_subset hz,hz.2.2⟩,?_⟩
  rintro ⟨hz,hr⟩
  exact ⟨(G.height hz.1.le).1.trans hz.2.1,hz.2,hr⟩

theorem compact : IsCompact G.Ω := by
  let L := Icc (-(F.ℓ W.d)) 0 ×ˢ closedBall (0:X) F.R₁
  have hk : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : G.Ω = {z ∈ L | G.h z.2 ≤ z.1} ∩ {z | ‖z.2‖ ≤ F.radius W.d z.1} := by
    ext z
    constructor
    · intro hz
      have ht : z.1 ∈ Icc (-(F.ℓ W.d)) 0 := ⟨hz.1,hz.2.1.2⟩
      exact ⟨⟨⟨ht,mem_closedBall_zero_iff.mpr (hz.2.2.trans (G.radius_bounds ht).2)⟩,hz.2.1.1⟩,
        hz.2.2⟩
    · intro hz
      exact ⟨hz.1.1.1.1,⟨hz.1.2,hz.1.1.1.2⟩,hz.2⟩
  have hh : ContinuousOn (fun z : Model => G.h z.2) L :=
    G.height_smooth.continuousOn.comp continuous_snd.continuousOn
      fun _ hz => closedBall_subset_ball F.R₁_lt hz.2
  rw [he]
  exact hk.of_isClosed_subset ((hk.isClosed.isClosed_le hh continuous_fst.continuousOn).inter
    (isClosed_le continuous_snd.norm (by unfold FamilyConstants.radius; fun_prop)))
      (fun _ hz => hz.1.1)

theorem pb_spec (hx : ‖x‖ < F.R₂) :
    G.pb x ∈ ψ.source ∧ ψ (G.pb x) = R.ι x ∧ (G.pb x).val = (G.Φ (0,x)).val :=
  ⟨ψ.map_target (G.target x hx),ψ.right_inv (G.target x hx),G.terminal x hx⟩

theorem cap_patch {r : ℝ} (hr : r ≤ F.R₂) :
    G.pb '' ball (0:X) r = ψ.source ∩ ψ ⁻¹' (R.ι '' ball (0:X) r) := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩
    have H := G.pb_spec ((mem_ball_zero_iff.mp hy).trans_le hr)
    exact ⟨H.1,y,hy,H.2.1.symm⟩
  · rintro ⟨hq,y,hy,he⟩
    exact ⟨y,hy,(congrArg ψ.symm he).trans (ψ.left_inv hq)⟩

theorem upper_patch : G.outer = ψ.source ∩ ψ ⁻¹' (R.ι '' ball (0:X) F.R₂) :=
  G.cap_patch le_rfl

theorem inner_patch : G.inner = ψ.source ∩ ψ ⁻¹' (R.ι '' ball (0:X) F.Rin) :=
  G.cap_patch (F.inner.trans F.R₁_lt).le

theorem transport : W.transport W.a W.b ⁻¹' G.inner ⊆ G.pa '' ball 0 F.R₁ := G.pullback

theorem transported {x : X} (hx : ‖x‖ < F.RV) :
    ∃ y : X, ‖y‖ < F.R₂ ∧ W.transport W.a W.b (G.pa x) = G.pb y ∧
      ‖y-x‖ ≤ F.C₀ * ((W.b.val-W.a.val)/W.r) := G.displacement x hx

theorem U_graph (r : ℝ) (hr : r ≤ F.RV) : G.pa '' ball (0:X) r ⊆ G.U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he,_⟩ := G.transported ((mem_ball_zero_iff.mp hx).trans_le hr)
  exact ⟨y,mem_ball_zero_iff.mpr hy,he.symm⟩

theorem graphs : G.ΓU ⊆ G.domain ∧ G.ΓV ⊆ G.domain ∧
    G.pa '' ball 0 F.RU ⊆ G.U ∧ G.pa '' ball 0 F.RV ⊆ G.U := by
  refine ⟨?_,?_,G.U_graph _ F.outer.le,G.U_graph _ le_rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact G.graph_mem ((mem_ball_zero_iff.mp hx).trans (F.outer.trans F.margin))
  · rintro _ ⟨x,hx,rfl⟩
    exact G.graph_mem ((mem_ball_zero_iff.mp hx).trans F.margin)

end FamilyGeometry
end Curvature.Registration
