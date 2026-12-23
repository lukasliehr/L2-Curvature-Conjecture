import Curvature.LowReference.Trilinear.Estimate
import Curvature.Recovery.Entry.Forcing

/-!
# The arrays (B5), (B6) and (B7) on a product with radial data

For `st:fd180-2:bilinear`. The scalar estimate for `A ∂φ` is applied to each entry φ of A for (B5)
and to each entry of `(TB,dB)` for (B6), and the finite arrays are summed. The full-face norms of
the section gradients of the arrays `A`, `dB`, `TB` are at most J and the norms of their spatial
derivatives on all leaves at most `𝔈`. For (B7) the multipliers are `R(e_α,e_β,e_j,T)`, with
normal contraction at most `|R·ℓ|`, so that the coarea estimate applies with the flux bound (B2).
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Trilinear

open Angular (Space Sphere)
open Bel (ChartPoint)
open Connection (Mat)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.Lapse (arrayNorm_injective curlArray slab)
open Optical.Lapse.Fields (leafSize_mono len_continuousOn)
open Optical.Lapse.Framed (entry_le_arrayNorm incl_slab len len_nonneg)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Strategy (Pair)
open Strategy.Provisional (Geometry PhasePair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The square sum over a product by the sum over the second index. -/
theorem array_slices {ι κ : Type*} [Fintype ι] [Fintype κ] (P : κ × ι → ℝ) :
    arrayNorm P ≤ ∑ i, arrayNorm fun k => P (k,i) := by
  have h : arrayNorm P = arrayNorm fun i => arrayNorm fun k => P (k,i) := by
    refine congrArg Real.sqrt ?_
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun i _ => (DivCurl.arrayNorm_sq _).symm
  rw [h]
  exact (Strategy.norm_le_sum _).trans_eq
    (Finset.sum_congr rfl fun i _ => abs_of_nonneg (arrayNorm_nonneg _))

variable {S d Λ m : ℝ} (G : Geometry S d) {b E : Fin 3 × Pair → ChartPoint → ℝ}

theorem bulk_slices {ι κ : Type*} [Fintype ι] [Fintype κ] {U : κ × ι → ChartPoint → ℝ}
    (hU : ∀ a, ContinuousOn (U a) (slab S)) : G.bulk U ≤ ∑ i, G.bulk fun k => U (k,i) := by
  have h : G.bulk U ≤ eLpNorm (∑ i, len fun k => U (k,i)) 2 G.dV :=
    eLpNorm_mono fun z => by
      rw [Real.norm_of_nonneg (len_nonneg _ _),Finset.sum_apply]
      exact (array_slices fun a => U a z).trans (le_abs_self _)
  exact h.trans (eLpNorm_sum_le (fun i _ => slab_measurable G
    (len_continuousOn fun k => hU (k,i))) one_le_two)

section Entries

variable {ι : Type*} [Fintype ι] {F : ι → ChartPoint → ℝ}

/-- An entry of an array has at most the screen of the array. -/
theorem entry_screen {σ : Sign} {θ : Sphere} {v : ℝ} {L : ℝ≥0∞}
    (h : eLpNorm (G.phases.screen σ θ F) 2 (G.phases.face σ θ v) ≤ L) (i : ι) :
    eLpNorm ((G.phases.signed σ θ).null.angularLength (F i ∘ incl)) 2 (G.phases.face σ θ v) ≤ L :=
  (eLpNorm_mono fun q => (entry_le_arrayNorm (fun i =>
    (G.phases.signed σ θ).null.angularLength (F i ∘ incl) q) i).trans (le_abs_self _)).trans h

/-- An entry of an array has at most the spatial derivatives of the array. -/
theorem entry_leaf {t : ℝ} (ht : t ∈ Icc 0 S) {e : ℝ≥0∞} (h : G.leafSize t 2 (G.d F) ≤ e) (i : ι) :
    G.leafSize t 2 (G.ds (F i)) ≤ e :=
  (leafSize_mono (U := G.d F) ht fun y _ => arrayNorm_injective (φ := fun j : Fin 3 => (j,i))
    (fun _ _ h => (Prod.mk.inj h).1) fun a => G.d F a y).trans h

end Entries

/-- The derivatives along the frame, `(TB,dB)`. -/
theorem along_smooth {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (G.along μ u) (slab S) :=
  (hu.fderivWithin G.unique (by simp)).clm_apply (G.e_smooth _)

section Bounds

variable (hb : ∀ a, ContDiffOn ℝ ∞ (b a) (slab S)) (X : ∀ a, G.RadialData (b a))
  (h₂ : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2) (hc : G.toFields.Comparison Λ)
  (hE : ∀ a, ContinuousOn (E a) (slab S))
  (hA : ∀ a, ∀ z ∈ slab S, G.pairs a z = curlArray (G.d b) a z + E a z)
include hb h₂ hc hE hA

/-- A finite array of functions with common bounds costs its number of entries. -/
theorem array_bound {ι : Type*} [Fintype ι] {F : ι → ChartPoint → ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (slab S)) {L e : ℝ≥0∞}
    (hL : ∀ i σ θ v, eLpNorm ((G.phases.signed σ θ).null.angularLength (F i ∘ incl)) 2
      (G.phases.face σ θ v) ≤ L) (he : ∀ i, ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.ds (F i)) ≤ e) :
    G.bulk (fun (a : Pair × ι) z => ∑ j, G.pairs (j,a.1) z * G.ds (F a.2) j z) ≤
      Fintype.card ι * (ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal (∑ a, (X a).budget) +
        G.mixed 2 ⊤ E * e) := by
  have hU (a : Pair × ι) :
      ContinuousOn (fun z => ∑ j, G.pairs (j,a.1) z * G.ds (F a.2) j z) (slab S) :=
    continuousOn_finsetSum _ fun j _ => (G.pairs_smooth _).continuousOn.mul
      (G.ds_smooth (hF a.2) j).continuousOn
  refine (bulk_slices G hU).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    scalar_bound G hb X h₂ hc hE hA (hF i) (hL i) (he i)).trans_eq ?_)
  rw [Finset.card_univ,nsmul_eq_mul]

/-- (B5): the entries of A as tests. -/
theorem transport_bound {L e : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm (G.phases.screen σ θ G.pairs) 2 (G.phases.face σ θ v) ≤ L)
    (he : ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.d G.pairs) ≤ e) :
    G.bulk (Recovery.ForcingClasses.transportArray G.toFramed) ≤
      18 * (ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal (∑ a, (X a).budget) +
        G.mixed 2 ⊤ E * e) := by
  have h := array_bound G hb X h₂ hc hE hA (F := G.pairs) G.pairs_smooth
    (fun i σ θ v => entry_screen G (hL σ θ v) i) fun i t ht => entry_leaf G ht (he t ht) i
  rwa [show Fintype.card (Fin 3 × Pair) = 18 from rfl] at h

/-- (B6): the entries of `TB` and `dB` as tests. -/
theorem potential_bound {P : Fin 3 → ChartPoint → Mat}
    (hP : ∀ l (κ : Pair), (fun y => P l y κ.val.1 κ.val.2) = b (l,κ)) {L e : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm (G.phases.screen σ θ (G.d b)) 2 (G.phases.face σ θ v) ≤ L)
    (hT : ∀ σ θ v, eLpNorm (G.phases.screen σ θ (G.dt b)) 2 (G.phases.face σ θ v) ≤ L)
    (he : ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.d (G.d b)) ≤ e)
    (hτ : ∀ t ∈ Icc 0 S, G.leafSize t 2 (G.d (G.dt b)) ≤ e) :
    G.bulk (G.potentialArray P) ≤ 72 * (ENNReal.ofReal (4 * Real.pi) * L *
      ENNReal.ofReal (∑ a, (X a).budget) + G.mixed 2 ⊤ E * e) := by
  have h₀ (a : Fin 3 × Pair) {z : ChartPoint} (hz : z ∈ slab S) :
      G.along 0 (b a) z = G.dt b a z := G.along_zero hz (b a)
  have h := array_bound G hb X h₂ hc hE hA
    (F := fun a : Fin 4 × (Fin 3 × Pair) => G.along a.1 (b a.2))
    (fun a => along_smooth G (hb a.2) a.1) (L := L) (e := e) (fun a σ θ v => by
      obtain ⟨μ,a⟩ := a
      refine Fin.cases ?_ (fun i => ?_) μ
      · rw [show G.along 0 (b a) ∘ incl = G.dt b a ∘ (incl : G.times × Space → ChartPoint) from
          funext fun q => h₀ a (incl_slab q)]
        exact entry_screen G (hT σ θ v) a
      · exact entry_screen G (hL σ θ v) (i,a)) fun a t ht => by
      obtain ⟨μ,a⟩ := a
      refine Fin.cases ?_ (fun i => ?_) μ
      · refine (leafSize_mono ht fun y hy => le_of_eq ?_).trans (entry_leaf G ht (hτ t ht) a)
        refine congrArg arrayNorm (funext fun i => ?_)
        exact congrArg (fun T : ChartPoint →L[ℝ] ℝ => T (G.e i.succ y))
          (fderivWithin_congr (fun z hz => h₀ a hz) (h₀ a hy))
      · exact entry_leaf G ht (he t ht) (i,a)
  rw [show Fintype.card (Fin 4 × (Fin 3 × Pair)) = 72 from rfl] at h
  refine (le_of_eq (congrArg G.bulk (funext fun a => funext fun z => ?_))).trans h
  change ∑ j : Fin 3, G.pairs (j,a.1) z * G.ds (G.along a.2.1 fun y =>
    P a.2.2.1 y a.2.2.2.val.1 a.2.2.2.val.2) j z = _
  rw [hP]

end Bounds

/-- (B7): the multipliers `R(e_α,e_β,e_j,T)` with the flux bound (B2). -/
theorem electric_bound (hb : ∀ a, ContDiffOn ℝ ∞ (b a) (slab S)) (X : ∀ a, G.RadialData (b a))
    (h₂ : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
    (hB : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), G.phases.flux σ θ a 0 ≤ ENNReal.ofReal m)
    {P : Fin 3 → ChartPoint → Mat}
    (hP : ∀ l (κ : Pair), (fun y => P l y κ.val.1 κ.val.2) = b (l,κ)) :
    G.bulk (G.electricArray P) ≤ 16 * (ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal m *
      ENNReal.ofReal (∑ a, (X a).budget)) := by
  let F (a : (Fin 4 × Fin 4) × (Fin 3 × Pair)) (z : ChartPoint) : ℝ :=
    ∑ j : Fin 3, G.ds (b a.2) j z * G.R (a.1.1,a.1.2,j.succ,0) z
  have hF : G.electricArray P = F := funext fun a => funext fun z => by
    change ∑ j : Fin 3, G.R (a.1.1,a.1.2,j.succ,0) z *
      G.ds (fun y => P a.2.1 y a.2.2.val.1 a.2.2.val.2) j z = _
    rw [hP]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have cR (i) : ContinuousOn (G.R i) (slab S) := (G.R_smooth i).continuousOn
  have cF (a) : ContinuousOn (F a) (slab S) := continuousOn_finsetSum _ fun j _ =>
    (G.ds_smooth (hb a.2) j).continuousOn.mul (cR _)
  have hu : {q : G.times × Space | q.1.val ∈ Icc 0 S} = univ :=
    eq_univ_of_forall fun q => q.1.property
  have h (a) : eLpNorm (F a) 2 G.dV ≤ ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal m *
      ENNReal.ofReal (X a.2).budget := by
    refine G.framed_coarea (hb a.2) (X a.2) (fun j => (continuousOn_iff_continuous_restrict.mp
      (cR (a.1.1,a.1.2,j.succ,0))).measurable) h₂ fun σ θ v => le_trans ?_ (hB σ θ v)
    rw [PhasePair.flux,hu,Measure.restrict_univ]
    exact eLpNorm_mono fun q => (curvature_le G.phases σ θ G.vacuum G.maximal (incl_slab q)
      a.1.1 a.1.2).trans (le_abs_self _)
  rw [hF]
  refine (bulk_entries G cF).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => (X a).budget_nonneg]
  rfl

end Curvature.LowReference.Trilinear
