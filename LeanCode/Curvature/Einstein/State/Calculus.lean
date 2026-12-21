import Curvature.Einstein.State.Metric
import Curvature.Einstein.State.Product

/-!
# Calculus of spatial jets with values in Sobolev spaces

Lemma 27.34. The graph description is used with each jet separately
in L². The first slot of a product supplies the L² factor, while
the other factors use the bounded representatives.

See `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : Field V}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {v : Field V}

namespace Curve

theorem congr (hu : Curve I k u) (he : ∀ t ∈ I, ∀ x, u t x = v t x) : Curve I k v := by
  refine ⟨fun t ht => by rw [← funext (he t ht)]; exact hu.continuous t ht,fun m =>
    ⟨hu.atOrder m,hu.regular m,fun t ht => ?_⟩⟩
  rw [← funext (he t ht)]
  exact hu.represents m ht

theorem add (hu : Curve I k u) (hv : Curve I k v) : Curve I k (u + v) := by
  refine ⟨fun t ht => (hu.continuous t ht).add (hv.continuous t ht),fun m =>
    ⟨_,(hu.regular m).add (hv.regular m),fun t ht => ?_⟩⟩
  simp only [Pi.add_apply, map_add]
  exact (Lp.coeFn_add _ _).trans ((hu.represents m ht).add (hv.represents m ht))

theorem sub (hu : Curve I k u) (hv : Curve I k v) : Curve I k (u - v) := by
  refine ⟨fun t ht => (hu.continuous t ht).sub (hv.continuous t ht),fun m =>
    ⟨_,(hu.regular m).sub (hv.regular m),fun t ht => ?_⟩⟩
  simp only [Pi.sub_apply, map_sub]
  exact (Lp.coeFn_sub _ _).trans ((hu.represents m ht).sub (hv.represents m ht))

theorem takeJet (hu : Curve I k u) (α : MultiIndex 3) : Curve I k (jets α u) := by
  apply of_jets (hu.boundedJets.takeJet α).smooth
  intro β
  exact (hu.l2_jets (α+β)).congr fun t ht x =>
    congrFun (derivs_repeated (hu.smooth ht) β α).symm x

theorem directional (hu : Curve I k u) (j : Fin 3) :
    Curve I k (fun t x => fderiv ℝ (u t) x (axis j)) := by
  apply (hu.takeJet (Mixed.unitIndex j)).congr
  intro t _ x
  simp only [jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Field V}
    (h : ∀ i ∈ s, Curve I k (f i)) :
    Curve I k (fun t x => ∑ i ∈ s, f i t x) :=
  iff_jets.mpr (L2Jets.sum s fun i hi => iff_jets.mp (h i hi))

theorem clm_apply {A : Field (V →L[ℝ] W)} (hu : Curve I k u) (ha : BoundedJets I k A) :
    Curve I k (fun t x => A t x (u t x)) := by
  have hh : L2Jets I k u := iff_jets.mp hu
  exact iff_jets.mpr (hh.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) ha)

theorem l2 (hu : Curve I k u) : L2Path I k u := by
  have h := hu.l2_jets 0
  rwa [show jets 0 u = u from funext fun _ => Mixed.derivs_zero _ _] at h

end Curve

section Multi

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    {Y : ∀ i, Field (F i)} {A : Field (ContinuousMultilinearMap ℝ F V)}

theorem multilinear_curve (ha : BoundedJets I k A) (hy : ∀ i, Curve I k (Y i)) :
    Curve I k (fun t x => A t x (fun i => Y i t x)) :=
  Curve.iff_jets.mpr (jet_products ha (fun i => (hy i).boundedJets) (fun i => (hy i).l2_jets))

end Multi

open Reduction (E State decode)

variable {T t : ℝ} {K L : Region} {G : Field E} {U Y : Field State}
theorem jet_regular (h : StatePath K L T G U) (hu : Curve (Icc (-T) T) k U)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    {u : ∀ i, Field (F i)} {A : E → ContinuousMultilinearMap ℝ F W}
    {O : Set E} (ho : IsOpen O) (ho' : Reduction.region L ⊆ O) (ha : ContDiffOn ℝ ∞ A O)
    (hy : ∀ i, Curve (Icc (-T) T) k (u i)) :
    BoundedJets (Icc (-T) T) k (fun s x => A (G s x)) ∧
    Curve (Icc (-T) T) k (fun s x => A (G s x) (fun i => u i s x)) := by
  have H := (h.boundedJets hu).comp (Reduction.region_compact L) ho ho' ha h.values
  exact ⟨H,multilinear_curve H hy⟩

variable {V₀ : Field State}
theorem StatePath.quadratic_curve (h : StatePath K L T G V₀) (hv : Curve (Icc (-T) T) k V₀) :
    Curve (Icc (-T) T) k (fun t x => Reduction.B (G t x) (V₀ t x) (V₀ t x)) :=
  hv.clm_apply (((h.boundedJets hv).reduced h.values).2.2.2.clm_apply hv.boundedJets)

theorem StatePath.rhs_curve (h : StatePath K L T G V₀)
    (hv : Curve (Icc (-T) T) k V₀) (hy : Curve (Icc (-T) T) k Y) :
    Curve (Icc (-T) T) k (rhs G V₀ Y) := by
  have hp := ((h.boundedJets hv).reduced h.values).2.2.1
  exact (h.quadratic_curve hv).sub (Curve.sum Finset.univ
    (f := fun j t x => Reduction.P (G t x) j (spatial Y j t x))
    fun j _ => (hy.directional j).clm_apply (hp j))

end Curvature.Einstein.Iteration
