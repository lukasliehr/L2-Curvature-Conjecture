import Curvature.Optical.MassiveShear.Coefficients.InverseMap
import Curvature.Optical.PhaseSlab.Incoming

/-!
# The unit normal as an array

For `st:fd116-1:coefficients`. Write `p = d_xu`. The formulas `b = (pᵀg⁻¹p)^{-1/2}` and
`N = -bg⁻¹p` show that `p-ω` has order `3/2` and that `b-1`, `N+ω` have order `1/2`. The covariant
differential `∇N` of the slice connection has order `3/2`, and the coefficients `D_xΦ(bN)` of `bN`
in the optical coordinates have order `0`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open AngularGeometry (innerForm)
open _root_.Curvature.Chart (Form)
open PhaseSlab (grad_pair)
open Sharp (X)

/-- The exchange of the slots as a linear map of bilinear maps. -/
def flipL (E E' F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] :
    (E →L[ℝ] E' →L[ℝ] F) →L[ℝ] E' →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.flip
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Bilinear arrays with their slots exchanged. -/
theorem Symbol.flip {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] {B : Box} {s : ℝ}
    {A : ℝ × Space × X → E →L[ℝ] E' →L[ℝ] F} (hA : Symbol B s A) :
    Symbol B s fun z => (A z).flip :=
  Symbol.post (F := E →L[ℝ] E' →L[ℝ] F) (G := E' →L[ℝ] E →L[ℝ] F) (flipL E E' F) hA

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The covector `p = d_xu`. -/
def covA (z : ℝ × Space × X) : Space →L[ℝ] ℝ := sx (G.phaseA P) z

/-- The slice gradient `g⁻¹p` of the phase. -/
def gradA (z : ℝ × Space × X) : Space := (G.metricA z).inverse (G.covA P z)

/-- The spatial null lapse `b`. -/
def lapseA (z : ℝ × Space × X) : ℝ := G.phase.b (z.1,z.2.1) (P.ang z.2.2)

/-- The unit normal `N` of the cuts in the slice. -/
def normalA (z : ℝ × Space × X) : Space :=
  PhaseSlab.normal G.phase (z.1,z.2.1) (P.ang z.2.2)

/-- The covariant differential `∇N` of the slice connection. -/
def shapeA (z : ℝ × Space × X) : Space →L[ℝ] Space :=
  sx (G.normalA P) z + (G.christoffelA z).flip (G.normalA P z)

/-- The components of `bN` in the optical coordinates. -/
def radialA (z : ℝ × Space × X) : ℝ × X := sx (G.mapA P) z (G.lapseA P z • G.normalA P z)

variable {G} {z : ℝ × Space × X}

theorem dx_eq (hz : z ∈ (G.box P.toWindow).dom) :
    PhaseSlab.dx G.phase (z.1,z.2.1) (P.ang z.2.2) = G.covA P z := by
  have h₁ := Symbol.hasFDerivAt_position (G.phaseA_smooth P) hz.1 z.2.1 hz.2.2
  have h₂ : mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun y => G.phase.u (z.1,y,P.ang z.2.2)) z.2.1 =
      G.covA P z := mfderiv_eq_fderiv.trans h₁.fderiv
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h₂ v

section Exterior

variable (h : G.Exterior)
include h

theorem Exterior.metric_invertible (hz : z ∈ (G.box P.toWindow).dom) :
    (G.metricA z).IsInvertible := by
  obtain ⟨Λ,h₁,hΛ⟩ := h.pinched
  exact pinched_invertible (one_pos.trans_le h₁) (hΛ z.1 hz.1 z.2.1)

theorem Exterior.gradU_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.phase.gradU (z.1,z.2.1) (P.ang z.2.2) = G.gradA P z := by
  refine (h.metric_invertible P hz).injective (ContinuousLinearMap.ext fun v => ?_)
  rw [gradA,(h.metric_invertible P hz).self_apply_inverse,← dx_eq P hz]
  exact grad_pair G.phase (p := (z.1,z.2.1)) hz.1 v

theorem Exterior.normalA_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.normalA P z = -(G.lapseA P z • G.gradA P z) := by
  rw [← h.gradU_eq P hz]
  rfl

theorem Exterior.metric_grad (hz : z ∈ (G.box P.toWindow).dom) (v : Space) :
    G.metricA z (G.gradA P z) v = G.covA P z v :=
  DFunLike.congr_fun ((h.metric_invertible P hz).self_apply_inverse (G.covA P z)) v

theorem Exterior.lapseA_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.lapseA P z = (√(G.covA P z (G.gradA P z)))⁻¹ := by
  have h₁ : G.lapseA P z = (G.slab.length (z.1,z.2.1)
      (G.phase.gradU (z.1,z.2.1) (P.ang z.2.2)))⁻¹ :=
    congrArg (·⁻¹) (G.phase.equation (z.1,z.2.1) hz.1 (P.ang z.2.2) (mem_univ _))
  rw [h₁,h.gradU_eq P hz,← h.metric_grad P hz]
  rfl

/-- The covector is the first component of the differential of the coordinates. -/
theorem Exterior.covA_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.covA P z = (ContinuousLinearMap.fst ℝ ℝ X).comp (sx (G.mapA P) z) := by
  have h₁ := Symbol.hasFDerivAt_position (h.mapA P).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (G.phaseA_smooth P) hz.1 z.2.1 hz.2.2
  refine h₂.unique ((HasFDerivAt.comp (g := (ContinuousLinearMap.fst ℝ ℝ X)) z.2.1
    (ContinuousLinearMap.hasFDerivAt _) h₁).congr_of_eventuallyEq (.of_forall fun y => ?_))
  exact (G.mapA_fst P (z.1,y,z.2.2)).symm

/-- `p-ω` has order `3/2`. -/
theorem Exterior.covA_sub :
    Symbol (G.box P.toWindow) (3/2) fun z => G.covA P z - innerForm Space (P.dir z.2.2) :=
  ((h.mapA_sub P).post (ContinuousLinearMap.compL ℝ Space (ℝ × X) ℝ (.fst ℝ ℝ X))).congr
    fun z hz => by
      rw [h.covA_eq P hz]
      rfl

omit h in
theorem inner_dir_smooth : ContDiffOn ℝ ∞ (fun ϑ => innerForm Space (P.dir ϑ)) P.W :=
  (innerForm Space).contDiff.comp_contDiffOn P.dir_smooth

theorem Exterior.covA_zero : Symbol (G.box P.toWindow) 0 (G.covA P) :=
  (h.covA_sub P).of_sub (by norm_num) (Symbol.angle (f := fun ϑ => innerForm Space (P.dir ϑ))
    (inner_dir_smooth P))

/-- `g⁻¹p-ω` has order `1/2`. -/
theorem Exterior.gradA_sub :
    Symbol (G.box P.toWindow) (1/2) fun z => G.gradA P z - P.dir z.2.2 := by
  have hi : (innerForm Space).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ Space).toContinuousLinearEquiv,rfl⟩
  have h₁ := ((h.inverse_sub P.toWindow).clm_apply (h.covA_zero P)).cast
    (s' := 1/2) (by norm_num)
  have h₂ := (((h.covA_sub P).post (innerForm Space).inverse).mono (s' := 1/2) (by norm_num))
  refine (h₁.add h₂).congr fun z hz => ?_
  have h₃ : (innerForm Space).inverse (innerForm Space (P.dir z.2.2)) = P.dir z.2.2 :=
    hi.inverse_apply_self _
  rw [map_sub,h₃,sub_apply,gradA]
  abel

theorem Exterior.gradA_zero : Symbol (G.box P.toWindow) 0 (G.gradA P) :=
  (h.gradA_sub P).of_sub (by norm_num) (Symbol.angle P.dir_smooth)

/-- `|∇u|²-1` has order `1/2`. -/
theorem Exterior.energy_sub :
    Symbol (G.box P.toWindow) (1/2) fun z => G.covA P z (G.gradA P z) - 1 := by
  have h₁ := (((h.covA_sub P).clm_apply (h.gradA_zero P)).mono (s' := 1/2) (by norm_num))
  have h₂ := ((Symbol.angle (B := G.box P.toWindow) (f := fun ϑ => innerForm Space (P.dir ϑ))
    (inner_dir_smooth P)).clm_apply
    (h.gradA_sub P)).cast (s' := 1/2) (by norm_num)
  refine (h₁.add h₂).congr fun z hz => ?_
  have h₃ : innerForm Space (P.dir z.2.2) (P.dir z.2.2) = 1 := P.dir_unit z.2.2
  rw [sub_apply,map_sub,h₃]
  ring

/-- `|∇u|²` stays in a compact subset of `(0,∞)`. -/
theorem Exterior.energy_range (hc : G.Coordinates) : ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧
    ∀ z ∈ (G.box P.toWindow).dom, G.covA P z (G.gradA P z) ∈ Icc a b := by
  obtain ⟨Λ,h₁,hΛ⟩ := h.pinched
  obtain ⟨K,h₂,hK⟩ := hc.map_bilipschitz P h
  have hp : 0 < Λ := one_pos.trans_le h₁
  have hk : 0 < K := two_pos.trans_le h₂
  have hΛK : 1 ≤ Λ * K := one_le_mul_of_one_le_of_one_le h₁ (by linarith)
  refine ⟨(Λ * (Λ * K)^2)⁻¹,K * (Λ * K),by positivity,?_,?_,fun z hz => ?_⟩
  · exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hΛK))
  · exact one_le_mul_of_one_le_of_one_le (by linarith) hΛK
  have hg := hΛ z.1 hz.1 z.2.1
  have hd := hK z hz
  set w := G.gradA P z with hw
  have hn := norm_nonneg w
  have h₃ : Λ⁻¹ * ‖w‖^2 ≤ G.covA P z w := by
    rw [← h.metric_grad P hz]
    exact hg.2 w
  have h₄ (v : Space) : |G.covA P z v| ≤ K * ‖v‖ := by
    rw [h.covA_eq P hz]
    exact (norm_fst_le _).trans (hd.1 v)
  have h₅ : ‖w‖ ≤ Λ * K := by
    have h₆ := h₃.trans ((le_abs_self _).trans (h₄ w))
    rcases hn.eq_or_lt with h₇ | h₇
    · rw [← h₇]
      positivity
    · rw [inv_mul_le_iff₀ hp,sq] at h₆
      exact le_of_mul_le_mul_right (h₆.trans_eq (by ring)) h₇
  have h₆ : 1 ≤ Λ * K * ‖w‖ := by
    let v := G.invC P z (1,0)
    have h₇ : G.covA P z v = 1 := by
      rw [h.covA_eq P hz]
      exact congrArg Prod.fst (hc.map_invC P h hz (1,0))
    have h₈ : ‖v‖ ≤ K := by
      have h₉ := hd.2 v
      rw [hc.map_invC P h hz] at h₉
      simpa using h₉
    have h₉ : G.covA P z v ≤ Λ * ‖w‖ * ‖v‖ := by
      rw [← h.metric_grad P hz]
      refine (le_abs_self _).trans (((G.metricA z).le_opNorm₂ w v).trans ?_)
      gcongr
      exact hg.1
    rw [h₇] at h₉
    refine h₉.trans ?_
    rw [mul_right_comm Λ K]
    exact mul_le_mul_of_nonneg_left h₈ (by positivity)
  constructor
  · refine le_trans ?_ h₃
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hp).le
    rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_pow,mul_comm]
    exact one_le_pow₀ h₆
  · exact (le_abs_self _).trans ((h₄ w).trans (mul_le_mul_of_nonneg_left h₅ hk.le))

variable (hc : G.Coordinates)
include hc

/-- `b-1` has order `1/2`. -/
theorem Exterior.lapseA_sub : Symbol (G.box P.toWindow) (1/2) fun z => G.lapseA P z - 1 := by
  obtain ⟨a,b,h₀,h₁,h₂,hr⟩ := h.energy_range P hc
  have hs : ContDiffOn ℝ ∞ (fun s : ℝ => (√s)⁻¹) (Ioi 0) := fun s hs =>
    ((Real.contDiffAt_sqrt (ne_of_gt hs)).inv (Real.sqrt_pos.mpr hs).ne').contDiffWithinAt
  have h₃ := h.energy_sub P
  refine (Symbol.comp_sub (f := fun s : ℝ => (√s)⁻¹) isOpen_Ioi (isCompact_Icc (a := a) (b := b))
    (fun s hs => h₀.trans_le hs.1) hs (h₃.of_sub (by norm_num) (Symbol.constant 1))
    (Symbol.constant 1) hr (fun _ _ => ⟨h₁,h₂⟩) h₃).congr fun z hz => ?_
  rw [h.lapseA_eq P hz,Real.sqrt_one,inv_one]

theorem Exterior.lapseA_zero : Symbol (G.box P.toWindow) 0 (G.lapseA P) :=
  (h.lapseA_sub P hc).of_sub (by norm_num) (Symbol.constant 1)

/-- `N+ω` has order `1/2`. -/
theorem Exterior.normalA_add :
    Symbol (G.box P.toWindow) (1/2) fun z => G.normalA P z + P.dir z.2.2 := by
  have h₁ := ((h.lapseA_sub P hc).smul (h.gradA_zero P)).cast (s' := 1/2) (by norm_num)
  refine (h₁.add (h.gradA_sub P)).neg.congr fun z hz => ?_
  rw [h.normalA_eq P hz,sub_smul,one_smul]
  abel

theorem Exterior.normalA_zero : Symbol (G.box P.toWindow) 0 (G.normalA P) :=
  (((h.normalA_add P hc).mono (s' := 0) (by norm_num)).sub (Symbol.angle P.dir_smooth)).congr
    fun _ _ => (add_sub_cancel_right _ _).symm

/-- The differential of the normal has order `3/2`. -/
theorem Exterior.normalA_deriv : Symbol (G.box P.toWindow) (3/2) (sx (G.normalA P)) := by
  refine ((h.normalA_add P hc).dx.cast (by norm_num)).congr fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_position (h.normalA_zero P hc).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (h.normalA_add P hc).smooth hz.1 z.2.1 hz.2.2
  exact (h₁.add_const (P.dir z.2.2)).unique h₂

/-- `∇N` has order `3/2`. -/
theorem Exterior.shapeA : Symbol (G.box P.toWindow) (3/2) (G.shapeA P) := by
  exact (h.normalA_deriv P hc).add
    (((h.christoffel P.toWindow).flip.clm_apply (h.normalA_zero P hc)).cast (by norm_num))

/-- The components of `bN` in the optical coordinates have order zero. -/
theorem Exterior.radialA : Symbol (G.box P.toWindow) 0 (G.radialA P) :=
  ((h.mapA_zero P).clm_apply (((h.lapseA_zero P hc).smul (h.normalA_zero P hc)).cast
    (s' := 0) (by norm_num))).cast (by norm_num)

end Exterior

end Geometry
end Curvature.Optical.MassiveShear
