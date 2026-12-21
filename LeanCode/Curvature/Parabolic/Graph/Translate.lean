import Curvature.Parabolic.Translation
import Curvature.Parabolic.Principal
import Curvature.Parabolic.Composition.Jet

/-!
# Translation of the energy equation and its principal term

At each time of agreement, the original trace, gradient and
ordered Hessian all use the same shift. The heat equation itself
is an equality of Bochner classes and holds almost everywhere.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Translate
open Sobolev (Domain Hs)
open Energy (μ realZero realEquation Square velocity path lift)
open Translation (energy fields energy_norm lower_comm partial_comm value)
local notation "X" => Domain 2
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {T s t : ℝ} {hT : 0 < T}

theorem zero (s : ℝ) (u : H s) : realTranslate s (0 : X) ℝ u = u := by
  apply Subtype.ext
  apply Hs.frequency_ext
  exact (realTranslate_frequency _ _ _).trans (.of_forall fun ξ => by
    simp [offset,Sobolev.kernel])

theorem laplace (s : ℝ) (h : X) (u : H (s+2)) :
    realLaplace s 2 ℝ (realTranslate (s+2) h ℝ u) =
      realTranslate s h ℝ (realLaplace s 2 ℝ u) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (realLaplace_frequency _ _).trans
    (EventuallyEq.trans ?_ (realTranslate_frequency _ _ _).symm)
  filter_upwards [realLaplace_frequency s u,realTranslate_frequency (s+2) h u] with ξ h₁ h₂
  rw [h₁,h₂,smul_comm]

def shifted (h : X) (w : realZero hT s 2) : realZero hT s 2 :=
  ⟨energy h w.val,Translation.energy_zero h w.property⟩

theorem norm_shifted (h : X) (w : realZero hT s 2) : ‖shifted h w‖ = ‖w‖ :=
  energy_norm h w.val

private theorem sub_ae {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : B →L[ℝ] A)
    (u : Square T A) (v : Square T B) (f : Square T A) :
    u - L.compLpL 2 (μ T) v = f ↔ ∀ᵐ r ∂μ T, u r - L (v r) = f r := by
  have he : ⇑(u - L.compLpL 2 (μ T) v) =ᵐ[μ T] fun r => u r - L (v r) := by
    filter_upwards [Lp.coeFn_sub u (L.compLpL 2 (μ T) v),L.coeFn_compLpL v] with r h₁ h₂
    exact h₁.trans (congrArg (u r - ·) h₂)
  exact ⟨fun h => he.symm.trans (EventuallyEq.of_eq (congrArg (fun z : Square T A => ⇑z) h)),
    fun h => Lp.ext (he.trans h)⟩

theorem equation_ae (w : realZero hT s 2) (f : Square T (H s)) :
    realEquation w.val f ↔ ∀ᵐ r ∂μ T,
      velocity w.val r - realLaplace s 2 ℝ (lift w.val r) = f r :=
  sub_ae (realLaplace s 2 ℝ) (velocity w.val) (lift w.val) f

private theorem equation_point (h : X) {u v f g : H s} {a b : H (s+2)}
    (hh : u - realLaplace s 2 ℝ a = f) (he : g = realTranslate s h ℝ f)
    (hl : b = realTranslate (s+2) h ℝ a) (hv : v = realTranslate s h ℝ u) :
    v - realLaplace s 2 ℝ b = g := by
  rw [hv,hl,laplace,← map_sub,hh,he]

theorem equation (h : X) {w : realZero hT s 2} {f g : Square T (H s)}
    (hw : realEquation w.val f)
    (hg : ∀ᵐ r ∂μ T, g r = realTranslate s h ℝ (f r)) :
    realEquation (shifted h w).val g := by
  apply (equation_ae ..).mpr
  change ∀ᵐ r ∂μ T, velocity (energy h w.val) r -
      realLaplace s 2 ℝ (lift (energy h w.val) r) = g r
  filter_upwards [(equation_ae w f).mp hw,hg,(fields h w.val).2.1,(fields h w.val).2.2]
    with r hh he hl hv
  exact equation_point h hh he hl hv

theorem first (s : ℝ) (i : Fin 2) (h : X) (u : H (s+1)) :
    D1 s i (realTranslate (s+1) h ℝ u) = realTranslate s h ℝ (D1 s i u) := by
  unfold D1
  rw [partial_comm]

theorem jet_value (hst : (4:ℝ)+1 ≤ t) (h : X) (u : H t) (x : X) :
    rep (jetOf hst (realTranslate t h ℝ u)) x = rep (jetOf hst u) (x+h) := by
  have hh : ((2:ℕ):ℝ)/2 < 4 := by norm_num
  apply PiLp.ext
  intro i
  rw [← disassemble_value hh (Fin 3),← disassemble_value hh (Fin 3) _ (x+h)]
  change rep (disassemble 4 2 (Fin 3) (jet 4 (realLower hst 2 ℝ _)) i) x =
    rep (disassemble 4 2 (Fin 3) (jet 4 (realLower hst 2 ℝ _)) i) (x+h)
  rw [jet_slot,jet_slot,lower_comm]
  cases i using Fin.cases with
  | zero => rw [jetSlot,Fin.cons_zero,lower_comm,value hh]
  | succ i => rw [jetSlot,Fin.cons_succ,first,value hh]

theorem hessian_value (hst : (4:ℝ)+2 ≤ t) (h : X) (u : H t) (x : X) :
    rep (D2Of hst (realTranslate t h ℝ u)) x = rep (D2Of hst u) (x+h) := by
  have hh : ((2:ℕ):ℝ)/2 < 4 := by norm_num
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [← disassemble_value hh (Fin 2 × Fin 2),← disassemble_value hh (Fin 2 × Fin 2) _ (x+h),
    D2Of_entry,D2Of_entry,lower_comm,first,first,value hh]

theorem principal_shift (h : X) (a b : Hs.realSpace 4 2 Mat)
    (he : ∀ x, rep b x = rep a (x+h)) (u : H 6) :
    principal b (realTranslate 6 h ℝ u) = realTranslate 4 h ℝ (principal a u) := by
  apply Translation.ext (by norm_num)
  intro x
  change rep (principal b (realTranslate 6 h ℝ u)) x =
    rep (realTranslate 4 h ℝ (principal a u)) x
  rw [value (by norm_num),principal_apply,principal_apply,
    matrixDot_apply,matrixDot_apply,he,hessian_value]

end Curvature.Parabolic.Graph.Translate
