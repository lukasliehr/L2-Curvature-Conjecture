import Curvature.Optical.Background.Partials
import Curvature.Parabolic.Fourier.Partial
import Curvature.Calculus.Interval

/-!
# Recovering differentiability of a translated family

The evaluation lemma recovers a vector-valued derivative from
a separating family of bounded functionals, provided the proposed
derivative is continuous in the norm of the target. The second lemma
assembles the parameter and displacement columns on an open set.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Translation
open Sobolev (Domain axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem separated_derivative [CompleteSpace E] {ι : Type*} (L : ι → E →L[ℝ] ℝ)
    (hL : ∀ x y, (∀ i, L i x = L i y) → x = y) {f v : ℝ → E}
    (hv : Continuous v) (hd : ∀ i t, HasDerivAt (fun r => L i (f r)) (L i (v t)) t)
    (t : ℝ) : HasDerivAt f (v t) t := by
  have he : f = fun s => f 0 + ∫ r in (0:ℝ)..s, v r := by
    funext s
    apply hL
    intro i
    rw [map_add,← (L i).intervalIntegral_comp_comm (hv.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd i r)
        (((L i).continuous.comp hv).intervalIntegrable _ _),add_sub_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt).const_add _

variable {d n m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def columns (A : Fin d → E) : Domain d →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (A i)

theorem columns_apply (A : Fin d → E) (x : Domain d) :
    columns A x = ∑ i, x i • A i := by
  simp only [columns,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem columns_smooth {U : Set Y} {A : Fin d → Y → E}
    (ha : ∀ i, ContDiffOn ℝ m (A i) U) :
    ContDiffOn ℝ m (fun x => columns (fun i => A i x)) U := by
  unfold columns
  refine ContDiffOn.sum fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (Domain d) E) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
    (ha i)

theorem partial_derivative {U : Set (Domain d)} {f : Domain d → E}
    {A : Fin d → Domain d → E} (ho : IsOpen U) (ha : ∀ i, ContinuousOn (A i) U)
    (hd : ∀ i x, x ∈ U → HasDerivAt (fun t : ℝ => f (x+t • axis i)) (A i x) 0)
    {x : Domain d} (hx : x ∈ U) :
    HasFDerivAt f (columns (fun i => A i x)) x := by
  obtain ⟨hc,he⟩ := Optical.coordinate_partials ho ha hd
  have hh : fderiv ℝ f x = columns (fun i => A i x) :=
    ContinuousLinearMap.ext fun v => (he x hx v).trans (columns_apply _ v).symm
  rw [← hh]
  exact ((hc.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt

theorem joint_succ {U : Set (Domain d)} {f : Domain d × Domain n → E}
    {A : Fin d → Domain d × Domain n → E} {B : Fin n → Domain d × Domain n → E}
    (ho : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ m (A i) (U ×ˢ univ))
    (hb : ∀ i, ContDiffOn ℝ m (B i) (U ×ˢ univ))
    (h₁ : ∀ i z, z ∈ U ×ˢ univ →
      HasDerivAt (fun t : ℝ => f (z.1+t • axis i,z.2)) (A i z) 0)
    (h₂ : ∀ i z, z ∈ U ×ˢ univ →
      HasDerivAt (fun t : ℝ => f (z.1,z.2+t • axis i)) (B i z) 0) :
    ContDiffOn ℝ (m+1 : ℕ) f (U ×ˢ univ) := by
  let V := U ×ˢ (univ : Set (Domain n))
  let D := fun z => columns (fun i => A i z)
  let G := fun z => columns (fun i => B i z)
  have ho' : IsOpen V := ho.prod isOpen_univ
  have hd : ContDiffOn ℝ m D V := columns_smooth ha
  have hg : ContDiffOn ℝ m G V := columns_smooth hb
  have hh := Optical.continuous_partials (f := f) ho' hd.continuousOn hg.continuousOn
    (fun z hz => partial_derivative (A := fun i y => A i (y,z.2)) ho
      (fun i => (ha i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hy => ⟨hy,trivial⟩))
      (fun i y hy => h₁ i (y,z.2) ⟨hy,trivial⟩) hz.1)
    (fun z hz => partial_derivative (A := fun i y => B i (z.1,y)) isOpen_univ
      (fun i => (hb i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hz.1,trivial⟩))
      (fun i y _ => h₂ i (z.1,y) ⟨hz.1,trivial⟩) (mem_univ z.2))
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen ho']
  refine ⟨fun z hz => (hh.2 z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hc := (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ (Domain d) (Domain n)))).add
    (hg.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ (Domain d) (Domain n))))
  exact hc.congr (fun z hz => (hh.2 z hz).fderiv)

end Curvature.Parabolic.Translation
