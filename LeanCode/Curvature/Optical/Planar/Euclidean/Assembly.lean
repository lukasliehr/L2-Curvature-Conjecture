import Curvature.Optical.Planar.Euclidean.Column

/-!
# Assembling a vector primitive on common rays

Intersect the finite family of full-measure ray sets first, then
integrate the finite expansion there at every upper time. All
spatial L² representatives are recovered from that same primitive.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff slab time primitive majorant primitive_eq)
open Fourier.ProductL2 (slice slice_of_ae)
open Sobolev (L2Class)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Output (T : ℝ) (F : ℝ × X → E) : Prop where
  rays : ∀ᵐ x ∂volume, Integrable (fun s => F (s,x)) (time T)
  mem : ∀ t ∈ Icc 0 T, MemLp (fun x => primitive T F (t,x)) 2 volume
  continuous : ContinuousOn (slice volume (primitive T F)) (Icc 0 T)

theorem Output.slice_ae {F : ℝ × X → E} (h : Output T F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(slice volume (primitive T F) t) =ᵐ[volume] fun x => primitive T F (t,x) :=
  Fourier.ProductL2.coe_slice (h.mem t ht)

theorem Output.congr {F G : ℝ × X → E} (h : Output T F) (he : F =ᵐ[slab T] G) :
    Output T G := by
  have ha (t : ℝ) : (fun x => primitive T F (t,x)) =ᵐ[volume] fun x => primitive T G (t,x) :=
    (Sharp.primitive_congr he).mono fun _ hx => hx t
  refine ⟨?_,fun t ht => (h.mem t ht).ae_eq (ha t),h.continuous.congr ?_⟩
  · filter_upwards [h.rays,Sharp.ae_rays he] with x hx hx'
    exact hx.congr hx'
  · intro t ht
    exact slice_of_ae ((ha t).symm.trans (h.slice_ae ht).symm)

end Curvature.Optical.Planar.Euclidean

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff time primitive majorant primitive_eq)
open Fourier.ProductL2 (slice slice_of_ae)
open Sobolev (L2Class)
variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] {C : Cutoff} {A : ℝ≥0∞}
    {f : ι → ℝ × X → ℂ} {F : ℝ × X → E}
attribute [local instance] Sharp.Energy.complete

theorem expand (v : ι → E) (hf : ∀ i, Scalar C T (f i) A)
    (he : ∀ z, F z = ∑ i, f i z • v i) :
    ∀ᵐ x ∂volume, Integrable (fun s => F (s,x)) (time T) ∧
      ∀ t, primitive T F (t,x) = ∑ i, primitive T (f i) (t,x) • v i := by
  filter_upwards [ae_all_iff.mpr (fun i => (hf i).rays)] with x hx
  have hi (i) : Integrable (fun s => f i (s,x) • v i) (time T) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (v i)).integrable_comp (hx i)
  have he' : Integrable (fun s => F (s,x)) (time T) := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => hi i
  refine ⟨he',fun t => ?_⟩
  have hm : majorant T F x < ⊤ := hasFiniteIntegral_iff_enorm.mp he'.2
  have hn (i) : majorant T (f i) x < ⊤ := hasFiniteIntegral_iff_enorm.mp (hx i).2
  rw [primitive_eq hm]
  simp_rw [he,primitive_eq (hn _)]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  exact Finset.sum_congr rfl fun _ _ => integral_smul_const _ _

theorem assemble (hT : 0 < T) (v : ι → E) (hf : ∀ i, Scalar C T (f i) A)
    (he : ∀ z, F z = ∑ i, f i z • v i) :
    Output T F ∧ Bands.fourier C ⊤ T (primitive T F) ≤ (∑ i, ‖v i‖ₑ) * A := by
  choose U hu hB using fun i => (hf i).path
  have hx := expand v hf he
  have ht (t : Icc 0 T) : ⇑(vector v U t) =ᵐ[volume] fun x => primitive T F (t.val,x) := by
    refine (Lp.coeFn_finsetSum Finset.univ (fun i => column (v i) (U i t))).trans ?_
    filter_upwards [hx,ae_all_iff.mpr fun i => hu i t,
      ae_all_iff.mpr fun i => column_ae (v i) (U i t)] with x h hU hc
    rw [h.2,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i,hU i]
  have hs (t : Icc 0 T) : slice volume (primitive T F) t.val = vector v U t :=
    slice_of_ae (ht t).symm
  refine ⟨⟨hx.mono fun _ h => h.1,fun t h => (Lp.memLp _).ae_eq (ht ⟨t,h⟩),?_⟩,
    vector_sum C hT v U hB hs⟩
  exact continuousOn_iff_continuous_restrict.mpr ((vector_continuous v U).congr fun t => (hs t).symm)

end Curvature.Optical.Planar.Euclidean
