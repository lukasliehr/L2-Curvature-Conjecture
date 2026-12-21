import Curvature.Graph.ExactH.Classical
import Curvature.Geometry.LocalInverse

/-!
# Local embedding of a spacelike graph

At a point choose a linear left inverse of the immersion differential.
After this fixed projection the inverse function theorem applies on
an open neighbourhood. It supplies a smooth local left inverse of the
original immersion, with the original height regularity.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

theorem induced_apply (hZ : DifferentiableAt ℝ Z (f x,x))
    (hf : DifferentiableAt ℝ f x) (i j : Fin 3) :
    induced G Z (f x,x) (fderiv ℝ f x) i j =
      G (immersion Z f x) (fderiv ℝ (immersion Z f) x (axis i))
        (fderiv ℝ (immersion Z f) x (axis j)) := by
  rw [immersion_derivative hZ hf,immersion_derivative hZ hf]
  rfl

theorem spacelike (hZ : DifferentiableAt ℝ Z (f x,x))
    (hf : DifferentiableAt ℝ f x)
    (hp : (induced G Z (f x,x) (fderiv ℝ f x)).PosDef)
    (v : X) (hv : v ≠ 0) :
    0 < G (immersion Z f x) (fderiv ℝ (immersion Z f) x v)
      (fderiv ℝ (immersion Z f) x v) := by
  have hn : v.ofLp ≠ 0 := fun h => hv (congrArg (WithLp.toLp 2) h)
  have he := hp.dotProduct_mulVec_pos hn
  rw [star_trivial] at he
  let L := fderiv ℝ (immersion Z f) x
  let A := G (immersion Z f x)
  change 0 < A (L v) (L v)
  rw [applied_sum L v,map_sum A,sum_apply]
  simp only [map_smul A,smul_apply,smul_eq_mul,map_sum,map_smul]
  refine he.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  change v i * (∑ j, induced G Z (f x,x) (fderiv ℝ f x) i j * v j) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [induced_apply hZ hf]
  unfold A L
  ring

theorem rank_three (hZ : DifferentiableAt ℝ Z (f x,x))
    (hf : DifferentiableAt ℝ f x)
    (hp : (induced G Z (f x,x) (fderiv ℝ f x)).PosDef) :
    Function.Injective (fderiv ℝ (immersion Z f) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  by_contra hv
  have he := spacelike hZ hf hp v hv
  rw [h,map_zero] at he
  exact lt_irrefl _ he

theorem local_embedding {k : ℕ∞ω} (hk : 1 ≤ k)
    (ho : IsOpen Ω) (hV : IsOpen V) (hZ : ContDiffOn ℝ k Z V)
    (hf : ContDiffOn ℝ k f Ω) (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hx : x ∈ Ω) (hp : (induced G Z (f x,x) (fderiv ℝ f x)).PosDef) :
    ∃ (U : Set X) (L : Einstein.X →L[ℝ] X) (e : OpenPartialHomeomorph X X),
      U = e.source ∧ x ∈ U ∧ U ⊆ Ω ∧ Topology.IsEmbedding (U.restrict (immersion Z f)) ∧
      ContDiffOn ℝ k (immersion Z f) U ∧ ContDiffOn ℝ k e.symm e.target ∧
      ∀ y ∈ U, L (immersion Z f y) ∈ e.target ∧ e.symm (L (immersion Z f y)) = y := by
  let Y := immersion Z f
  have hn := (zero_lt_one.trans_le hk).ne'
  have hy : ContDiffOn ℝ k Y Ω := hZ.comp (hf.prodMk contDiffOn_id) hgraph
  have hi := rank_three ((hZ.contDiffAt (hV.mem_nhds (hgraph _ hx))).differentiableAt hn)
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt hn) hp
  obtain ⟨P,hP⟩ := (fderiv ℝ Y x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := P.toContinuousLinearMap
  have hd : fderiv ℝ (L ∘ Y) x = (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap := by
    rw [(L.hasFDerivAt.comp x ((hy.contDiffAt (ho.mem_nhds hx)).differentiableAt hn).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hP v
  obtain ⟨e,he,hm,hs,_,hc⟩ := smoothLocalInverse ho hx (L.contDiff.comp_contDiffOn hy) hk hd
  refine ⟨e.source,L,e,rfl,hm,hs,?_,hy.mono hs,hc,fun y h => ?_⟩
  · have hh : Topology.IsEmbedding (e.source.restrict e) :=
      Topology.IsEmbedding.subtypeVal.comp e.toHomeomorphSourceTarget.isEmbedding
    apply Topology.IsEmbedding.of_comp (continuousOn_iff_continuous_restrict.mp
      (hy.continuousOn.mono hs)) L.continuous
    rw [he] at hh
    exact hh
  · have hh := congrFun he y
    change L (Y y) ∈ _ ∧ e.symm (L (Y y)) = y
    rw [← show e y = L (Y y) from hh]
    exact ⟨e.map_source h,e.left_inv h⟩

end Curvature.Graph
