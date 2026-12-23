import Curvature.Optical.MassiveShear.Differentiation.Covariance
import Curvature.Optical.MassiveShear.Setting
import Curvature.Optical.MassiveShear.Split

/-!
# The shifted block on test functions in the charts of a cut

For `st:a19-massive-shear:differentiation`. In the parallel chart the inverse of the shift bounds a
test function and its covariant gradient by the shifted expression, and the range of the shift on
test functions is dense, since the closed block is the closure of its restriction to them. Both
statements are carried to any other framed chart of the cut by the isometry between the planes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere)
open Heat.Parameter (Time)
open Massive (Area Coordinates Plane W₂ block₂ clifford₂ shift shift_apply)
open Massive.Graph (graphCost)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- The expression of the shifted block on classical functions. -/
def shifted (L : Plane) (φ : X → W₂) (y : X) : W₂ := block₂.expr L φ y + Complex.I • φ y

theorem shifted_smooth (L : Plane) {φ : X → W₂} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (shifted L φ) :=
  (block₂.expr_smooth L hφ).continuous.add (hφ.continuous.const_smul Complex.I)

theorem shifted_compact (L : Plane) {φ : X → W₂} (hφ : HasCompactSupport φ) :
    HasCompactSupport (shifted L φ) :=
  (block₂.expr_compact L hφ).add (hφ.smul_left (f := fun _ => Complex.I))

/-- The a priori bound and the dense range of the shifted block in the area `L²` of a plane. -/
structure AreaCore (L : Plane) (C : ℝ) : Prop where
  bound : ∀ φ : X → W₂, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    eLpNorm φ 2 L.area ≤ ENNReal.ofReal C * eLpNorm (shifted L φ) 2 L.area ∧
    eLpNorm (block₂.grad L φ) 2 L.area ≤ ENNReal.ofReal C * eLpNorm (shifted L φ) 2 L.area
  dense : ∀ g : X → W₂, MemLp g 2 L.area → ∀ δ : ℝ, 0 < δ → ∃ φ : X → W₂, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧ eLpNorm (fun y => shifted L φ y - g y) 2 L.area ≤ ENNReal.ofReal δ

/-- Membership in the graph of a shift. -/
theorem mem_shift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {T : H →ₗ.[ℂ] H} {c : ℂ}
    {u w : H} : (u,w) ∈ (shift T c).graph ↔ (u,w - c • u) ∈ T.graph := by
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y,rfl,h₂⟩
    have h₃ : T (⟨y.val,y.property⟩ : T.domain) + c • y.val = w := h₂
    refine ⟨⟨y.val,y.property⟩,rfl,?_⟩
    change T (⟨y.val,y.property⟩ : T.domain) = w - c • y.val
    rw [← h₃,add_sub_cancel_right]
  · rintro ⟨y,rfl,h₂⟩
    have h₃ : T y = w - c • y.val := h₂
    refine ⟨⟨y.val,y.property⟩,rfl,?_⟩
    change T y + c • y.val = w
    rw [h₃,sub_add_cancel]

/-- Approximation in the graph of the shifted closure. -/
theorem shift_approx {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {T : H →ₗ.[ℂ] H}
    (hT : T.IsClosable) {c : ℂ} {u z : H} (h : (u,z) ∈ (shift T.closure c).graph) {δ : ℝ}
    (hδ : 0 < δ) : ∃ a b : H, (a,b) ∈ T.graph ∧ ‖b + c • a - z‖ ≤ δ + ‖c‖ * δ := by
  have h₁ := mem_shift.mp h
  rw [← hT.graph_closure_eq_closure_graph] at h₁
  obtain ⟨⟨a,b⟩,hab,hd⟩ := Metric.mem_closure_iff.mp h₁ δ hδ
  have h₂ : ‖u - a‖ ≤ δ := dist_eq_norm u a ▸ (le_max_left _ _).trans hd.le
  have h₃ : ‖z - c • u - b‖ ≤ δ := dist_eq_norm (z - c • u) b ▸ (le_max_right _ _).trans hd.le
  refine ⟨a,b,hab,?_⟩
  have h₄ : b + c • a - z = -(z - c • u - b) + c • (a - u) := by
    rw [smul_sub]
    abel
  rw [h₄]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [norm_neg]
  · rw [norm_smul,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg c)

/-- The seminorm of a function is the norm of its class. -/
theorem eLpNorm_class {E : Type*} [NormedAddCommGroup E] {μ : Measure X} (z : Lp E 2 μ) {f : X → E}
    (h : ⇑z =ᵐ[μ] f) : eLpNorm f 2 μ = ENNReal.ofReal ‖z‖ := by
  rw [← eLpNorm_congr_ae h,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top z)]

private theorem le_parts {a b c : ℝ} (h₀ : 0 ≤ b) (h : b^2 = a^2 + c^2) : a ≤ b ∧ c ≤ b := by
  constructor <;> by_contra! h₁ <;> nlinarith [sq_nonneg a,sq_nonneg c]

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The class of a test function solves the shifted equation. -/
theorem test_inverse {φ : X → W₂} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {u z : Area (D.cut v θ t) W₂} (hu : ⇑u =ᵐ[(D.cut v θ t).area] φ)
    (hz : ⇑z =ᵐ[(D.cut v θ t).area] shifted (D.cut v θ t) φ) : u = D.inverse v θ t z := by
  refine D.inverse_unique v θ (mem_shift.mpr ?_)
  refine LinearPMap.le_graph_of_le (block₂.core (D.cut v θ t)).le_closure ?_
  refine (block₂.mem_graph_core (D.cut v θ t)).mpr ⟨φ,hφ,hc,hu,?_⟩
  filter_upwards [Lp.coeFn_sub z (Complex.I • u),Lp.coeFn_smul Complex.I u,hu,hz]
    with y h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄]
  exact add_sub_cancel_right _ _

/-- The shifted block on test functions of a cut in the parallel chart. -/
theorem areaCore : AreaCore (D.cut v θ t) (graphCost T.C) where
  bound φ hφ hc := by
    have h₁ : MemLp φ 2 (D.cut v θ t).area := hφ.continuous.memLp_of_hasCompactSupport hc
    have h₂ : MemLp (block₂.grad (D.cut v θ t) φ) 2 (D.cut v θ t).area :=
      (block₂.grad_smooth _ hφ).continuous.memLp_of_hasCompactSupport (block₂.grad_compact _ hc)
    have h₃ : MemLp (shifted (D.cut v θ t) φ) 2 (D.cut v θ t).area :=
      (shifted_smooth _ hφ).memLp_of_hasCompactSupport (shifted_compact _ hc)
    let w : block₂.gradGraph (D.cut v θ t) := ⟨WithLp.toLp 2 (h₁.toLp _,h₂.toLp _),
      subset_closure ⟨φ,hφ,hc,h₁.coeFn_toLp,h₂.coeFn_toLp⟩⟩
    obtain ⟨u,hu,hb⟩ := D.inverse_bound v θ t (h₃.toLp _)
    have he : u = w := block₂.include₁_injective (D.cut v θ t) clifford₂.metric
      (hu.trans (D.test_inverse v θ t hφ hc h₁.coeFn_toLp h₃.coeFn_toLp).symm)
    rw [he] at hb
    obtain ⟨h₅,h₆⟩ := le_parts (norm_nonneg w) (block₂.gradGraph_norm (D.cut v θ t) w)
    have h₀ : 0 ≤ graphCost T.C := zero_le_one.trans T.one_graph
    rw [eLpNorm_class _ h₁.coeFn_toLp,eLpNorm_class _ h₂.coeFn_toLp,
      eLpNorm_class _ h₃.coeFn_toLp,← ENNReal.ofReal_mul h₀]
    exact ⟨ENNReal.ofReal_le_ofReal (h₅.trans hb),ENNReal.ofReal_le_ofReal (h₆.trans hb)⟩
  dense g hg δ hδ := by
    let z : Area (D.cut v θ t) W₂ := hg.toLp g
    obtain ⟨a,b,hab,h₄⟩ := shift_approx (clifford₂.closable (D.cut v θ t))
      (D.inverse_graph v θ t z) (half_pos hδ)
    obtain ⟨φ,hφ,hc,ha,hb⟩ := (block₂.mem_graph_core (D.cut v θ t)).mp hab
    refine ⟨φ,hφ,hc,?_⟩
    have h₂ : ⇑(b + Complex.I • a - z) =ᵐ[(D.cut v θ t).area]
        fun y => shifted (D.cut v θ t) φ y - g y := by
      filter_upwards [Lp.coeFn_sub (b + Complex.I • a) z,Lp.coeFn_add b (Complex.I • a),
        Lp.coeFn_smul Complex.I a,ha,hb,hg.coeFn_toLp] with y e₁ e₂ e₃ e₄ e₅ e₆
      rw [e₁,Pi.sub_apply,e₂,Pi.add_apply,e₃,Pi.smul_apply,e₄,e₅]
      exact congrArg (_ - ·) e₆
    rw [eLpNorm_class _ h₂]
    refine ENNReal.ofReal_le_ofReal (h₄.trans_eq ?_)
    rw [Complex.norm_I,one_mul,add_halves]

end Prepared

/-- Both statements hold in every framed chart of the same cut. -/
theorem AreaCore.transport {L₁ L₂ : Plane} (m : Passage L₁ L₂) {C : ℝ} (h : AreaCore L₁ C) :
    AreaCore L₂ C := by
  have hn {φ : X → W₂} (hφ : Continuous φ) :
      eLpNorm (m.pull φ) 2 L₁.area = eLpNorm φ 2 L₂.area := by
    rw [← eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable m.preserving]
    exact eLpNorm_congr_norm_ae (.of_forall fun x => m.pull_norm x)
  have hs {φ : X → W₂} (hφ : ContDiff ℝ ∞ φ) :
      shifted L₁ (m.pull φ) = m.pull (shifted L₂ φ) := funext fun x => by
    change block₂.expr L₁ (m.pull φ) x + Complex.I • carry (m.R x) (φ (m.map x)) =
      carry (m.R x) (block₂.expr L₂ φ (m.map x) + Complex.I • φ (m.map x))
    rw [m.expr_pull x hφ,(m.frameMatrix x).carry_add,(m.frameMatrix x).carry_smul]
  refine ⟨fun φ hφ hc => ?_,fun g hg δ hδ => ?_⟩
  · have h₁ := h.bound (m.pull φ) (m.pull_smooth hφ) (m.pull_compact hc)
    rw [hs hφ,hn hφ.continuous,hn (shifted_smooth L₂ hφ)] at h₁
    refine ⟨h₁.1,le_trans (le_of_eq ?_) h₁.2⟩
    rw [← eLpNorm_comp_measurePreserving
      (block₂.grad_smooth L₂ hφ).continuous.aestronglyMeasurable m.preserving]
    exact eLpNorm_congr_norm_ae (.of_forall fun x => (m.grad_pull_norm x hφ).symm)
  · obtain ⟨g₀,hc₀,hs₀,hg₀⟩ := MemLp.exist_eLpNorm_sub_le (p := 2)
      ENNReal.ofNat_ne_top one_le_two hg (half_pos hδ)
    have h₁ : MemLp (m.pull g₀) 2 L₁.area :=
      (m.pull_smooth hs₀).continuous.memLp_of_hasCompactSupport (m.pull_compact hc₀)
    obtain ⟨ψ,hψ,hψc,hd⟩ := h.dense _ h₁ (δ/2) (half_pos hδ)
    have h₂ : m.pull (m.symm.pull ψ) = ψ := m.symm.symm_pull ψ
    have h₃ := m.symm.pull_smooth hψ
    refine ⟨m.symm.pull ψ,h₃,m.symm.pull_compact hψc,?_⟩
    have h₄ : eLpNorm (fun y => shifted L₂ (m.symm.pull ψ) y - g₀ y) 2 L₂.area ≤
        ENNReal.ofReal (δ/2) := by
      rw [← hn (φ := fun y => shifted L₂ (m.symm.pull ψ) y - g₀ y)
        ((shifted_smooth L₂ h₃).sub hs₀.continuous)]
      refine le_trans (le_of_eq (congrArg (eLpNorm · 2 L₁.area) (funext fun x => ?_))) hd
      change carry (m.R x) (_ - _) = _
      rw [(m.frameMatrix x).carry_sub]
      change m.pull (shifted L₂ (m.symm.pull ψ)) x - m.pull g₀ x = _
      rw [← hs h₃,h₂]
    have h₅ : (fun y => shifted L₂ (m.symm.pull ψ) y - g y) =
        (fun y => shifted L₂ (m.symm.pull ψ) y - g₀ y) + (g₀ - g) := funext fun y => by
      simp only [Pi.add_apply,Pi.sub_apply]
      abel
    rw [h₅]
    refine (eLpNorm_add_le (((shifted_smooth L₂ h₃).sub hs₀.continuous).aestronglyMeasurable)
      (hs₀.continuous.aestronglyMeasurable.sub hg.1) one_le_two).trans ?_
    rw [eLpNorm_sub_comm g₀ g]
    refine (add_le_add h₄ hg₀).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le,add_halves]

end Curvature.Optical.MassiveShear
