import Curvature.Connection.Setting.Charts
import Curvature.Connection.Setting.LeafNorm
import Curvature.Connection.Setting.Slab

/-!
# Maximal foliation, adapted frame and operators

Definition 37.1 (`st:connection:setting`). The clock straightening
acts on ambient open sets. In a leaf chart the remaining three
coordinates are an open local diffeomorphism after extension, even
if the actual portion of the leaf is one-sided.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
open Harmonic (X)

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem smooth_kSq (i j : Spatial) : SmoothScalar I (C.kSq i j) := by
  unfold kSq
  exact SmoothScalar.sum _ fun l => (C.smooth_k i l).mul (C.smooth_k l j)

theorem smooth_normSqK : SmoothScalar I C.normSqK := by
  unfold normSqK
  simp only [sq]
  exact SmoothScalar.sum _ fun i => SmoothScalar.sum _ fun j =>
    (C.smooth_k i j).mul (C.smooth_k i j)

theorem smooth_traceCubeK : SmoothScalar I C.traceCubeK := by
  unfold traceCubeK
  exact SmoothScalar.sum _ fun i => SmoothScalar.sum _ fun j => SmoothScalar.sum _ fun l =>
    ((C.smooth_k i j).mul (C.smooth_k j l)).mul (C.smooth_k l i)

theorem smooth_normSqA : SmoothScalar I C.normSqA := by
  unfold normSqA
  simp only [sq]
  exact SmoothScalar.sum _ fun i => (C.smooth_a i).mul (C.smooth_a i)

theorem lieBracket (X Y : ∀ q : M, TangentSpace I q) (p : M) :
    bracket C.metric.toSmoothMetric X Y p = VectorField.mlieBracket I X Y p :=
  Cartan.torsion C.metric.toSmoothMetric X Y p

theorem curvature_op {X Y Z : ∀ q : M, TangentSpace I q}
    (hX : SmoothField I X) (hY : SmoothField I Y) (hZ : SmoothField I Z) (p : M) :
    C.metric.mixed p (X p) (Y p) (Z p) =
      C.metric.vectorDerivative (fun q => C.metric.vectorDerivative Z q (Y q)) p (X p) -
      C.metric.vectorDerivative (fun q => C.metric.vectorDerivative Z q (X q)) p (Y p) -
      C.metric.vectorDerivative Z p (VectorField.mlieBracket I X Y p) :=
  Cartan.mixed_commutator C.atlas C.metric.toSmoothMetric isOpen_univ (mem_univ p)
    (fun q _ => hX q) (fun q _ => hY q) (fun q _ => hZ q)

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

omit [FiniteDimensional ℝ E] in
include L in
private theorem inclusion_rank {p : N} {f : X → E} {W : Set X}
    (R : ChartRepresentative J I j p (j p) p f W) :
    Function.Injective (fderiv ℝ f (extChartAt J p p)) := by
  have hp := mem_extChartAt_source (I := J) p
  intro u v huv
  obtain ⟨u,rfl⟩ := (chartD_invertible J hp).surjective u
  obtain ⟨v,rfl⟩ := (chartD_invertible J hp).surjective v
  have hd := L.smooth.mdifferentiable (by simp) p
  rw [R.deriv hp R.mem hd, R.deriv hp R.mem hd] at huv
  exact congrArg (chartD J p p)
    (L.injective p ((chartD_invertible I (mem_extChartAt_source (j p))).injective huv))

include C L in
theorem level_coordinates (p : N) :
    ∃ (ψ : OpenPartialHomeomorph E (ℝ × X)) (χ : OpenPartialHomeomorph X X),
      extChartAt I (j p) (j p) ∈ ψ.source ∧ extChartAt J p p ∈ χ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ContDiffOn ℝ ∞ χ χ.source ∧ ContDiffOn ℝ ∞ χ.symm χ.target ∧
      (∀ q ∈ (extChartAt I (j p)).source, extChartAt I (j p) q ∈ ψ.source →
        (ψ (extChartAt I (j p) q)).1 = t q) ∧
      (∀ q ∈ (extChartAt J p).source, extChartAt J p q ∈ χ.source →
        extChartAt I (j p) (j q) ∈ ψ.source ∧
          ψ (extChartAt I (j p) (j q)) = (s,χ (extChartAt J p q))) := by
  have hp := mem_extChartAt_source (I := J) p
  have hj := mem_extChartAt_source (I := I) (j p)
  obtain ⟨G,u,ψ,_,A,_,_,_,hψ,hψ',_,he⟩ := C.clock_chart hj isOpen_univ (mem_univ _)
  obtain ⟨f,W,R⟩ := L.extension p p (j p) hp hj
  let Ω := W ∩ f ⁻¹' ψ.source
  let x := extChartAt J p p
  let F := Prod.snd ∘ ψ ∘ f
  have ho : IsOpen Ω :=
    R.smooth.continuousOn.isOpen_inter_preimage R.isOpen ψ.open_source
  have hx : x ∈ Ω := by
    refine ⟨R.mem,?_⟩
    rw [mem_preimage, R.agrees p hp R.mem]
    exact A.mem
  have hf : ContDiffOn ℝ ∞ F Ω :=
    contDiff_snd.comp_contDiffOn (hψ.comp (R.smooth.mono inter_subset_left) inter_subset_right)
  have heq (q) (hq : q ∈ (extChartAt J p).source) (hu : extChartAt J p q ∈ Ω) :
      extChartAt I (j p) (j q) ∈ ψ.source ∧
      ψ (extChartAt I (j p) (j q)) = (s,F (extChartAt J p q)) := by
    have hm : extChartAt I (j p) (j q) ∈ ψ.source := by
      rw [← R.agrees _ hq hu.1]
      exact hu.2
    exact ⟨hm,Prod.ext ((he _ (R.mapsTo _ hq hu.1) hm).trans (L.height q))
      (by simp only [F,Function.comp_apply,R.agrees _ hq hu.1])⟩
  let k := fun y => (s,F y)
  have hs : EqOn f (ψ.symm ∘ k) ((extChartAt J p).target ∩ Ω) := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := (extChartAt J p).surjOn hy.1
    have H := heq _ hq hy.2
    rw [Function.comp_apply, show k _ = _ from H.2.symm, ψ.left_inv H.1, R.agrees _ hq hy.2.1]
  have hi : Function.Injective (fderiv ℝ F x) := by
    have hfx : k x ∈ ψ.target := by
      rw [show k x = _ from (heq _ hp hx).2.symm]
      exact ψ.map_source A.mem
    have hD := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hK := (hasFDerivAt_const s x).prodMk hD
    have hL := ((hψ'.contDiffAt (ψ.open_target.mem_nhds hfx)).differentiableAt
      (by simp)).hasFDerivAt.comp x hK
    have hm : x ∈ (extChartAt J p).target ∩ Ω := ⟨mem_extChartAt_target _,hx⟩
    have dh := hasFDerivAt_unique_on (((uniqueDiffOn_extChartAt_target p).inter ho) x hm) hm
      ((R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)).differentiableAt (by simp)).hasFDerivAt hL hs
    intro v w hv
    apply inclusion_rank L R
    rw [dh, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply, zero_apply, zero_apply, hv]
  obtain ⟨χ,hχ,hpχ,hsub,h₁,h₂⟩ := smoothLocalInverse_of_injective ho hx hf (by simp) hi
  refine ⟨ψ,χ,A.mem,hpχ,hψ,hψ',h₁,h₂,he,fun q hq hχ' => ?_⟩
  rw [hχ]
  exact heq q hq (hsub hχ')

end Setting
end Curvature.Connection
