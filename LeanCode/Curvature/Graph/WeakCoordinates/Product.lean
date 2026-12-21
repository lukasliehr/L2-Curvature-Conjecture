import Curvature.Graph.WeakCoordinates.Basic

/-!
# Multiplication by a smooth function on a chart

The two weak product rules of `st:fm030-1:weak-coordinates` require
bounds only on compact subsets. For an array target the scalar
coefficient multiplies the full array at once.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph

open Sobolev
open Green (LocalLp)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}

def productFirst (η : X → ℝ) (f : X → E) (A : X → X →L[ℝ] E) (x : X) :
    X →L[ℝ] E :=
  η x • A x + (fderiv ℝ η x).smulRight (f x)

def productSecond (η : X → ℝ) (f : X → E) (A : X → X →L[ℝ] E)
    (H : X → X →L[ℝ] X →L[ℝ] E) (x : X) : X →L[ℝ] X →L[ℝ] E :=
  η x • H x + (fderiv ℝ η x).smulRight (A x) + ((fderiv ℝ η x).smulRight (A x)).flip +
    ((ContinuousLinearMap.smulRightL ℝ X E).flip (f x)).comp (fderiv ℝ (fderiv ℝ η) x)

theorem productFirst_apply (x v : X) :
    productFirst η f A x v = η x • A x v + fderiv ℝ η x v • f x := rfl

theorem productSecond_apply (x v w : X) :
    productSecond η f A H x v w = η x • H x v w + fderiv ℝ η x v • A x w +
      fderiv ℝ η x w • A x v + fderiv ℝ (fderiv ℝ η) x v w • f x := rfl

theorem local_smul (hf : LocalLp volume Ω p f) (hη : ContinuousOn η Ω) :
    LocalLp volume Ω p (fun x => η x • f x) := by
  intro K hk hK
  exact (hf _ hk hK).smul (local_continuous (p := ⊤) hη _ hk hK)

theorem WeakOne.mul (h : WeakOne Ω p f A) (hη : ContDiffOn ℝ ∞ η Ω) :
    WeakOne Ω p (fun x => η x • f x) (productFirst η f A) := by
  refine ⟨local_smul h.value hη.continuousOn,?_,fun i => (h.weak i).mul_cutoff hη⟩
  intro i K hk hK
  have hc : ContinuousOn (fun x => fderiv ℝ η x (axis i)) Ω :=
    (hη.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply continuousOn_const
  exact (local_smul (h.first i) hη.continuousOn K hk hK).add (local_smul h.value hc K hk hK)

theorem WeakOne.add {B : X → X →L[ℝ] E} (h : WeakOne Ω p f A) (h' : WeakOne Ω p g B) :
    WeakOne Ω p (fun x => f x + g x) (fun x => A x + B x) :=
  ⟨fun K hk hc => (h.value K hk hc).add (h'.value K hk hc),
    fun i K hk hc => (h.first i K hk hc).add (h'.first i K hk hc),
    fun i => (h.weak i).add (h'.weak i)⟩

theorem WeakOne.congr {B : X → X →L[ℝ] E} (h : WeakOne Ω p f A) (hf : EqOn f g Ω)
    (ha : EqOn A B Ω) : WeakOne Ω p g B := by
  refine ⟨?_,?_,?_⟩
  · intro K hk hc
    exact (h.value K hk hc).ae_eq ((ae_restrict_mem hc.measurableSet).mono
      fun _ hx => hf (hk hx))
  · intro i K hk hc
    exact (h.first i K hk hc).ae_eq ((ae_restrict_mem hc.measurableSet).mono
      fun _ hx => DFunLike.congr_fun (ha (hk hx)) _)
  · intro i
    exact (h.weak i).congr ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => hf hx)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => DFunLike.congr_fun (ha hx) _)

theorem WeakOne.sum {ι : Type*} [Fintype ι] {u : ι → X → E} {G : ι → X → X →L[ℝ] E}
    (h : ∀ i, WeakOne Ω p (u i) (G i)) :
    WeakOne Ω p (fun x => ∑ i, u i x) (fun x => ∑ i, G i x) := by
  refine ⟨fun K hk hc => memLp_finsetSum _ (fun i _ => (h i).value K hk hc),?_,?_⟩
  · intro i K hk hc
    simp only [sum_apply]
    exact memLp_finsetSum _ (fun j _ => (h j).first i K hk hc)
  · intro i
    simp only [sum_apply]
    exact HasWeakDeriv.finset_sum _ (fun j _ => (h j).weak i)

theorem WeakTwo.mul (h : WeakTwo Ω p f A H) (hη : ContDiffOn ℝ ∞ η Ω) :
    WeakTwo Ω p (fun x => η x • f x) (productFirst η f A) (productSecond η f A H) := by
  refine of_columns (h.toWeakOne.mul hη) fun j => ?_
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ η) Ω := hη.fderiv_of_isOpen Ω.isOpen (by simp)
  have he : ContDiffOn ℝ ∞ (fun x => fderiv ℝ η x (axis j)) Ω := hd.clm_apply contDiffOn_const
  refine (((h.column j).mul hη).add (h.toWeakOne.mul he)).congr (fun _ _ => rfl) ?_
  intro x hx
  have heq : fderiv ℝ (fun x => fderiv ℝ η x (axis j)) x =
      (fderiv ℝ (fderiv ℝ η) x).flip (axis j) := by
    rw [fderiv_clm_apply ((hd.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (differentiableAt_const (axis j))]
    simp
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,productFirst_apply,ContinuousLinearMap.flip_apply,heq,productSecond_apply,
    add_assoc]

end Curvature.Graph
