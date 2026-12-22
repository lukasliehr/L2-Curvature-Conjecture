import Curvature.Initial.BranchProducts.Row
import Curvature.Initial.BranchEnergy.Classical

/-!
# Scalar control in horizontal Fourier classes

Lemma 49.34, `st:fd062-2:parabolic`. Keep the actual function
together with its Sobolev bound. Products on the closed time
interval will use the representatives of the planar multipliers.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


abbrev Scalar := Plane → ℂ

def Controlled (b M : ℝ) (f : Scalar) : Prop :=
  ∃ v : Horizontal b, Represents f v ∧ ‖v‖ ≤ M

namespace Controlled
variable {b c A B : ℝ} {f g : Scalar}

theorem exact_norm {v : Horizontal b} (hv : Represents f v) :
    Controlled b ‖v‖ f := ⟨v,hv,le_rfl⟩

theorem norm_le (h : Controlled b A f) {v : Horizontal b} (hv : Represents f v) :
    ‖v‖ ≤ A := by
  obtain ⟨u,hu,he⟩ := h
  exact (congrArg norm (hv.unique hu)).trans_le he

theorem nonneg (h : Controlled b A f) : 0 ≤ A := by
  obtain ⟨u,_,he⟩ := h
  exact (norm_nonneg _).trans he

theorem enlarge (h : Controlled b A f) (he : A ≤ B) : Controlled b B f := by
  obtain ⟨u,hu,hs⟩ := h
  exact ⟨u,hu,hs.trans he⟩

theorem lower (h : Controlled b A f) (he : c ≤ b) : Controlled c A f := by
  obtain ⟨u,hu,hs⟩ := h
  exact ⟨_,hu.lower he,(Hs.norm_lower_le he _).trans hs⟩

theorem derivative (h : Controlled b A f) (hs : ContDiff ℝ ∞ f) (i : Fin 2)
    (he : b-1 = c) : Controlled c A (part i f) := by
  subst c
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨_,BranchProducts.derivative_rep i hu hs,
    ((Horizontal.FourierDerivative.derivative b i).le_of_opNorm_le
      (Horizontal.FourierDerivative.norm_le _ _) _).trans ((one_mul _).trans_le hv)⟩

theorem add (h : Controlled b A f) (k : Controlled b B g) : Controlled b (A+B) (f+g) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := k
  exact ⟨u+v,BranchEnergy.rep_add hu hv,(norm_add_le ..).trans (add_le_add he hv')⟩

theorem neg (h : Controlled b A f) : Controlled b A (-f) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨-u,?_,(norm_neg u).trans_le he⟩
  simpa only [Finset.univ_unique,Finset.sum_singleton,neg_one_smul,
    neg_one_mul,Pi.neg_def] using ForcedStrip.Norms.Represents.sum
      (ι := Unit) (u := fun _ => u) (f := fun _ => f) (fun _ => hu) (fun _ => -1)

theorem sub (h : Controlled b A f) (k : Controlled b B g) : Controlled b (A+B) (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem pair {f : Fin 2 → Scalar} (h : ∀ i, Controlled b A (f i)) :
    Controlled b (2*A) (∑ i, f i) := by
  rw [Fin.sum_univ_two,two_mul]
  exact (h 0).add (h 1)

theorem test (h : Controlled b A f) (φ : Core) :
    ‖∫ y, φ y * f y‖ ≤ A * ‖testMap (-b) φ‖ := by
  obtain ⟨u,hu,he⟩ := h
  rw [← hu.action]
  exact (Hs.action_norm_le u (schwartz φ)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end Controlled

def Multiplies (m : Scalar) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {b M : ℝ} {f : Scalar}, |b| ≤ 3/2 → Controlled b M f → Controlled b (K*M) (m*f)

namespace Multiplies
variable {m n : Scalar} {K L : ℝ}

theorem of_action (hK : 0 ≤ K) (hm : ContDiff ℝ ∞ m)
    (h : ∀ b : ℝ, |b| ≤ 3/2 → Nonempty (PlanarMultipliers.Action m b K)) :
    Multiplies m K := by
  refine ⟨hK,?_⟩
  rintro b M f hb ⟨u,hu,he⟩
  obtain ⟨A⟩ := h b hb
  exact ⟨_,A.smooth hm hu,(A.estimate u).trans (mul_le_mul_of_nonneg_left he hK)⟩

theorem mul (h : Multiplies m K) (k : Multiplies n L) : Multiplies (m*n) (K*L) := by
  refine ⟨mul_nonneg h.1 k.1,fun hb hf => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact h.2 hb (k.2 hb hf)

theorem add (h : Multiplies m K) (k : Multiplies n L) : Multiplies (m+n) (K+L) := by
  refine ⟨add_nonneg h.1 k.1,fun hb hf => ?_⟩
  rw [add_mul,add_mul]
  exact (h.2 hb hf).add (k.2 hb hf)

theorem enlarge (h : Multiplies m K) (hk : K ≤ L) : Multiplies m L :=
  ⟨h.1.trans hk,fun hb hf => (h.2 hb hf).enlarge (mul_le_mul_of_nonneg_right hk hf.nonneg)⟩

end Multiplies

end Curvature.Initial.StripParabolic
