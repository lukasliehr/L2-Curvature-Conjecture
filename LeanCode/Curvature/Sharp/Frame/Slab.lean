import Curvature.Sharp.Frame.Basic

/-!
# The fixed leaf conditions on a closed time interval

In (P1) and (P3) of `st:sharp-b:setting`, metric and frame
coefficients are smooth up to both faces. The temporal connection
is separate. No assumption on that connection is needed to
pass to any single time, including either endpoint.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

structure Slab (K T : ℝ) where
  time : T ∈ Ioc 0 1
  P : ℝ → Comparable K
  metric : ContDiffOn ℝ ∞ (fun z : ℝ × X => (P z.1).g z.2) (Icc 0 T ×ˢ univ)
  e : ℝ → X → Basis₂
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (Icc 0 T ×ˢ univ)
  ortho : ∀ t ∈ Icc 0 T, ∀ x i j, (P t).g x (e t x i) (e t x j) = if i = j then 1 else 0
  bound : eLpNorm (fun x => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (frameLength (P t) (e t) x)) 4 volume ≤
    ENNReal.ofReal K
  density : ∀ t ∈ Icc 0 T, densityBound (P t)

namespace Slab
variable {K T t : ℝ} (A : Slab K T)

include A in
theorem one_le : 1 ≤ K := (A.P 0).one_le

theorem smooth_at (ht : t ∈ Icc 0 T) (i : Fin 2) : ContDiff ℝ ∞ (fun x => A.e t x i) :=
  contDiffOn_univ.mp ((A.smooth i).comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)

def maximalLength (x : X) := ⨆ t ∈ Icc 0 T, ENNReal.ofReal (frameLength (A.P t) (A.e t) x)

theorem length_le (ht : t ∈ Icc 0 T) (x : X) :
    ‖frameLength (A.P t) (A.e t) x‖ₑ ≤ A.maximalLength x := by
  rw [← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ frameLength (A.P t) (A.e t) x from Real.sqrt_nonneg _)]
  exact le_iSup₂_of_le t ht le_rfl

theorem leaf_bound (ht : t ∈ Icc 0 T) :
    eLpNorm (frameLength (A.P t) (A.e t)) 4 volume ≤ ENNReal.ofReal K :=
  (eLpNorm_mono_enorm (g := A.maximalLength) (fun x => by
    rw [enorm_eq_self]
    exact A.length_le ht x)).trans A.bound

def leaf (t : ℝ) (ht : t ∈ Icc 0 T) : Leaf K :=
  ⟨A.P t,A.e t,A.smooth_at ht,A.ortho t ht,A.leaf_bound ht⟩

theorem leaf_density (ht : t ∈ Icc 0 T) : (A.leaf t ht).density := A.density t ht

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatial {f : ℝ → X → V} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => fderiv ℝ (f z.1) z.2) (Icc 0 T ×ˢ univ) := by
  let L : X →L[ℝ] ℝ × X := (0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)
  have hd := hf.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (m := ∞) (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := L))).congr ?_
  rintro ⟨s,x⟩ hx
  have he : HasFDerivAt (fun y : X => (s,y)) L x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id _)
  have hm : MapsTo (fun y : X => (s,y)) univ (Icc 0 T ×ˢ (univ : Set X)) :=
    fun _ hy => ⟨hx.1,hy⟩
  have hh := ((hf.differentiableOn (by simp) _ hx).hasFDerivWithinAt).comp x
    he.hasFDerivWithinAt hm
  exact (hh.hasFDerivAt univ_mem).fderiv

private def lower : (X →L[ℝ] Chart.Form X) →L[ℝ] (X →L[ℝ] Chart.Form X) :=
  LinearMap.toContinuousLinearMap {
    toFun := Chart.koszul
    map_add' u v := by
      ext a b c
      simp only [Chart.koszul_apply,add_apply]
      ring
    map_smul' t v := by
      ext a b c
      simp only [Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

theorem christoffel : ContDiffOn ℝ ∞
    (fun z : ℝ × X => Chart.christoffel (A.P z.1).g z.2) (Icc 0 T ×ˢ univ) := by
  have hd := spatial (f := fun s => (A.P s).g) A.time.1 A.metric
  have hi : ContDiffOn ℝ ∞ (fun z : ℝ × X => ((A.P z.1).g z.2).inverse) (Icc 0 T ×ˢ univ) :=
    fun z hz => by
      have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) ((A.P z.1).g z.2) :=
        ((A.P z.1).chart.invertible z.2 (mem_univ _)).contDiffAt_map_inverse
      exact he.comp_contDiffWithinAt z (A.metric z hz)
  exact ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] ℝ) X).contDiff.comp_contDiffOn hi).clm_comp
    (lower.contDiff.comp_contDiffOn hd)

theorem gradient (a i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X =>
      frameGradient (A.P z.1) (A.e z.1) z.2 (A.e z.1 z.2 a) i) (Icc 0 T ×ˢ univ) :=
  ((spatial (f := fun s x => A.e s x i) A.time.1 (A.smooth i)).clm_apply (A.smooth a)).add
    ((A.christoffel.clm_apply (A.smooth a)).clm_apply (A.smooth i))

theorem length_continuous : ContinuousOn
    (fun z : ℝ × X => frameLength (A.P z.1) (A.e z.1) z.2) (Icc 0 T ×ˢ univ) :=
  (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ =>
    ((A.metric.clm_apply (A.gradient a i)).clm_apply (A.gradient a i)).continuousOn).sqrt

end Slab
end Curvature.Sharp.Frame
