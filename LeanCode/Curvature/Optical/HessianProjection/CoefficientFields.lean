import Curvature.Optical.HessianProjection.AngleDivergence
import Curvature.Optical.HessianProjection.LocalFunctions
import Curvature.Optical.HessianProjection.Torsion
import Curvature.Optical.PhaseSlab.Expansion

/-!
# Smoothness of the canonical coefficients

For Lemma `st:PIV-B2:coefficients`. The zero extensions of the null second form `χ` and of the
screen one-form `Ξ = ζ+α^♭/2` are smooth covariant tensors on the slab, since
`α^♭ = k₁-ζ` on the screen. Hence `τ`, `Z = χ'(U,U)`, `z = Ξ'(U)` and `K = k(N',N')` are smooth
functions up to the included time faces.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} {r : ℕ}

section Slots

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The values of a smooth covariant tensor on smooth vector fields are smooth. -/
theorem smooth_eval {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} {Y : Fin r → ℝ × M → ℝ × E}
    (hT : SmoothTensor J T) (hY : ∀ i, SmoothVector J (Y i)) :
    SmoothFunction J E fun q => T q fun i => Y i q := fun χ hχ => by
  let C := (ContinuousLinearMap.id ℝ ((ℝ × E) [×r]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have h : ContDiff ℝ ∞ (fun w : ((ℝ × E) [×r]→L[ℝ] ℝ) × (Fin r → ℝ × E) => C fun _ => w) :=
    C.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  refine (h.comp_contDiffOn ((hT χ hχ).prodMk
    (contDiffOn_pi.mpr fun i => hY i χ hχ))).congr fun z hz => ?_
  obtain ⟨q,-,hy,rfl⟩ := region_point hz
  rw [coord_apply hy]
  change _ = repT χ T (coords χ q) fun i => rep χ (Y i) (coords χ q)
  simp only [rep_coords hy,repT_apply hχ hy]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A covariant spacetime tensor on the slab which depends on the spatial parts of its arguments
alone gives a smooth spatial tensor. -/
theorem smoothSlots_of_tensor {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T)
    {S : ℝ × M → E [×r]→L[ℝ] ℝ} (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → ∀ m : Fin r → ℝ × E,
      S q (fun i => (m i).2) = T q m) : SmoothSlots J S := fun l χ hχ => by
  refine ((hT χ hχ).const_smul (l 1)).congr fun z hz => ?_
  obtain ⟨q,hq,hy,rfl⟩ := region_point hz
  rw [repT_coords hy,repT_coords hy]
  refine ContinuousMultilinearMap.ext fun m => ?_
  rw [smul_apply,pull_apply,pull_apply,PhaseSlab.slots_apply,h q hq]
  have hl (c : ℝ) : l c = l 1 * c := by
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  exact hl _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The values of a smooth spatial tensor on smooth spatial fields are smooth. -/
theorem smooth_slots {S : ℝ × M → E [×r]→L[ℝ] ℝ} (hS : SmoothSlots J S) {Y : Fin r → ℝ × M → E}
    (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q)) :
    SmoothFunction J E fun q => S q fun i => Y i q :=
  smooth_eval (hS (.id ℝ ℝ)) hY

end Slots

section Fields

variable [IsManifold 𝓘(ℝ,G) ∞ A] (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}

/-- `Ξ = (ζ+k₁)/2`, since `α^♭ = k₁-ζ` on the screen. -/
theorem Xi_eq (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (Y : E) : Xi P p θ Y =
    1/2 * ((P.jet p θ).zeta ((0:ℝ),Y) + (P.jet p θ).kappa ((0:ℝ),Y)) := by
  have h₁ := (alpha_eq P hp hθ).1
  have h₂ : D.slice p (alpha P p θ) (projN P p θ Y) =
      -diff J (P.logb θ) p ((0:ℝ),projN P p θ Y) := by
    rw [h₁,map_neg,neg_apply,projN_symm P hp,(projection P hp hθ Y).2.2]
    exact congrArg Neg.neg ((D.grad_pair hp _ _).trans
      (diff_slice (P.smooth_logb hθ) hp D _).symm)
  have h₃ := zeta_sub P (p := p) (θ := θ) ((0:ℝ),Y)
  rw [proj_slice] at h₃
  change (P.jet p θ).zeta ((0:ℝ),Y) +
    (1/2:ℝ) * D.slice p (alpha P p θ) (projN P p θ Y) = _
  rw [h₂,← h₃]
  ring

variable (hθ : θ ∈ O)
include hθ

/-- The zero extension of `χ` is smooth on the slab. -/
theorem smooth_chi : SmoothSlots J fun q => two (chi P q θ) := by
  refine smoothSlots_of_tensor ((PositivePhase.comp_chi (P := P) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)) fun q hq m => ?_
  have hl := P.laws hq hθ
  change (P.jet q θ).chi ((0:ℝ),(m 0).2) ((0:ℝ),(m 1).2) = (P.jet q θ).chi (m 0) (m 1)
  have h (X : ℝ × E) : P.proj q θ ((0:ℝ),X.2) = P.proj q θ X := by
    rw [proj_snd P hq,proj_snd P hq]
  rw [← hl.chi_proj_left,← hl.chi_proj_right,← hl.chi_proj_left (m 0),← hl.chi_proj_right _ (m 1)]
  exact congrArg₂ (fun X Y => (P.jet q θ).chi X Y) (h (m 0)) (h (m 1))

/-- The zero extension of `Ξ` is smooth on the slab. -/
theorem smooth_Xi : SmoothSlots J fun q => one (Xi P q θ) := by
  have h₁ := (PositivePhase.comp_zeta (P := P) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)
  have h₂ := (PositivePhase.comp_kappa (P := P) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)
  have h₃ : SmoothTensor J fun q => (1/2:ℝ) • (one (P.jet q θ).zeta + one (P.jet q θ).kappa) :=
    fun χ hχ => (((h₁ χ hχ).add (h₂ χ hχ)).const_smul (1/2:ℝ)).congr fun z hz => by
      ext m
      rfl
  refine smoothSlots_of_tensor h₃ fun q hq m => ?_
  have hl := P.laws hq hθ
  have h : P.proj q θ ((0:ℝ),(m 0).2) = P.proj q θ (m 0) := by
    rw [proj_snd P hq,proj_snd P hq]
  change Xi P q θ (m 0).2 = (1/2:ℝ) * ((P.jet q θ).zeta (m 0) + (P.jet q θ).kappa (m 0))
  rw [Xi_eq P hq hθ,← hl.zeta_proj,← hl.kappa_proj,← hl.zeta_proj (m 0),← hl.kappa_proj (m 0)]
  exact congrArg (fun X => 1/2 * ((P.jet q θ).zeta X + (P.jet q θ).kappa X)) h

/-- The expansion is smooth on the slab. -/
theorem smooth_tau : SmoothFunction J E fun q => tau P q θ :=
  ((joint_tau P).comp (chart_mem_maximalAtlas θ) (PositivePhase.preferred_angle hθ)).regular
    (PositivePhase.preferred_angle hθ)

variable (hθ' : θ' ∈ O)

/-- `K = k(N',N')` is smooth on the slab. -/
theorem smooth_K : SmoothFunction J E fun q => K P q θ :=
  (PositivePhase.comp_delta (P := P) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)

include hθ'

/-- `Z = χ'(U,U)` is smooth on the slab. -/
theorem smooth_Z : SmoothFunction J E fun q => Z P q θ θ' :=
  smooth_slots (smooth_chi P hθ') (Y := fun _ q => U P q θ θ') fun _ => smooth_U P hθ hθ'

/-- `z = Ξ'(U)` is smooth on the slab. -/
theorem smooth_z : SmoothFunction J E fun q => z P q θ θ' :=
  smooth_slots (smooth_Xi P hθ') (Y := fun _ q => U P q θ θ') fun _ => smooth_U P hθ hθ'

end Fields

end Curvature.Optical.Canonical
