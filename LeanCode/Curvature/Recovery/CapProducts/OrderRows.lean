import Curvature.Recovery.CapProducts.TwoCaps
import Curvature.Recovery.CapProducts.WordSources

/-!
# The rows of the cap induction

Preparation for Lemma `st:fd177-1:induction-step`. A represented array is bounded in `L²` by its
budget and a common bound of the members of the family. For an array `d^n U` with regular entries
and represented Laplacian the scalar Hessian bound (b), applied to every entry, therefore controls
`d^(n+2) U`. The array `d^j TA` is represented by `d^(j+1) A₀`, `d^j 𝐑` and `𝒬_j`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X laplacian volumeMeasure)

/-- A common bound of the members bounds a combination by its budget. -/
theorem Combo.norm_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {p : ℝ≥0∞} {Q : Set (Z → ℝ)}
    {k : ℝ} {z : Z → ℝ} (h : Combo Q k z) (hp : 1 ≤ p) (hm : ∀ F ∈ Q, AEStronglyMeasurable F μ)
    {R : ℝ≥0∞} (hR : ∀ F ∈ Q, eLpNorm F p μ ≤ R) : eLpNorm z p μ ≤ ENNReal.ofReal k * R := by
  have hr : Represented Q k fun x (_ : Unit) => z x := represented_iff.mpr
    ⟨fun _ => k,fun _ => h,by rw [Fintype.sum_unique]⟩
  have h₁ := hr.norm_le hp id hm hR
  have he : (fun x => arrayNorm fun _ : Unit => z x) = fun x => ‖z x‖ :=
    funext fun x => DivCurl.arrayNorm_scalar _
  simp only [id] at h₁
  rwa [he,eLpNorm_norm] at h₁

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

local notation "𝓔" => entries I (slabFrame C)

/-- The words of length `j` on the `TA` row of the connection sources. The products of two entries
of `(A,A₀)` become members of `𝒬_j`. -/
theorem rate_word_represented (j : ℕ) :
    Represented (slabQuadratic C B j ∪ (𝓔 (j + 1) (timeArray C) ∪ 𝓔 j (curvatureField C)))
      (3 ^ j * 2 ^ j * (18 * 17)) (jet C j (spaceRate C)) := by
  have hc := connectionArray_smooth C B
  have hs := sourceArray_smooth C
  have hlow {u : M → ℝ} (hu : u ∈ lowEntries C * lowEntries C) : u ∈ slabProducts C B 2 0 2 := by
    obtain ⟨v,hv,w,hw,rfl⟩ := hu
    exact products_mul (products_first (low_subset C B hv)) (products_first (low_subset C B hw))
  rw [← frameJet_slab]
  refine (rate_represented C).jets (slabFrame_smooth C) ?_ j (by positivity) ?_
  · rintro u ((hu | hu) | hu)
    · exact slab_entries_smooth C (timeArray_smooth C) u hu
    · exact slab_entries_smooth C (curvature_smooth C) u hu
    · exact products_smooth (slabFrame_smooth C) hc hs u (hlow hu)
  · rintro u hu W rfl
    have h₁ : (1:ℝ) ≤ 2 ^ W.length := one_le_pow₀ (by norm_num)
    rcases hu with (hu | hu) | hu
    · refine (Combo.of_mem (.inr (.inl ?_))).mono Subset.rfl h₁
      rw [add_comm]
      exact entries_word hu W
    · refine (Combo.of_mem (.inr (.inr ?_))).mono Subset.rfl h₁
      have h := entries_word hu W
      rwa [zero_add] at h
    · refine (products_word (slabFrame_smooth C) hc hs (hlow hu) W).mono (fun v hv => .inl ?_)
        (by norm_num)
      rw [add_comm] at hv
      exact mem_quadratic hv le_rfl (Nat.zero_le 1)

end Slab

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH N : ℝ} {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {n j : ℕ} {s : P.J}
  {Q : Set (X → ℝ)} {R : ℝ≥0∞} {F : X → ℝ}

/-- The members of `𝒬_j` are measurable. -/
theorem quadratic_measurable (hF : F ∈ capQuadratic P B s j) :
    AEStronglyMeasurable F (P.slab.leaves.measure s) := by
  rw [capQuadratic_eq] at hF
  obtain ⟨u,hu,rfl⟩ := hF
  have h := quadratic_smooth (slabFrame_smooth C) (connectionArray_smooth C B)
    (sourceArray_smooth C) u hu
  exact (leaf_entry_smooth (P.slab.level s) (U := fun p (_ : Unit) => u p) (fun _ => h)
    ()).continuous.aestronglyMeasurable

/-- The entries of `d^p U` are measurable and bounded by the array. -/
theorem capEntries_bound (hU : SmoothArray I U) {p : ℕ} (hF : F ∈ capEntries P s p U) :
    AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ P.slab.leaves.slice 2 (jet C p U) s :=
  ⟨(entry_norms hU hF).1.continuous.aestronglyMeasurable,(entry_norms hU hF).2.1 2⟩

/-- The scalar Hessian bound (b) for all entries of `d^n U` with a represented Laplacian. -/
theorem elliptic_jet (h : CapSetting P B η L CS CH) (hU : SmoothArray I U)
    (hr : ∀ b, EntryRegular P s fun x => jet C n U (P.leaf s x) b)
    (hQ : Represented Q N (capLap P s (jet C n U)))
    (hm : ∀ F ∈ Q, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) (hR : R < ⊤) :
    P.slab.leaves.slice 2 (jet C (n + 2) U) s ≤ ENNReal.ofReal (CH * N) * R := by
  obtain ⟨k,hk,hN⟩ := represented_iff.mp hQ
  have hj := hU.jet (C := C) n
  have hH : 0 ≤ CH := zero_le_one.trans h.one_le_H
  have hl (b : (Fin n → Fin 3) × κ) : eLpNorm (fun x => capLap P s (jet C n U) x b) 2
      (P.slab.leaves.measure s) ≤ ENNReal.ofReal (k b) * R :=
    (hk b).norm_le (by norm_num) (fun F hF => (hm F hF).1) fun F hF => (hm F hF).2
  have hc (b : (Fin n → Fin 3) × κ) : AEStronglyMeasurable
      (fun x => capLap P s (jet C n U) x b) (P.slab.leaves.measure s) := by
    rw [capLap_eq hj]
    exact (leaf_entry_smooth (P.slab.level s) hj.lapField b).continuous.aestronglyMeasurable
  have hs (b : (Fin n → Fin 3) × κ) :
      eLpNorm (LeafHessian.second (spatialFrame C (P.slab.level s)) fun x =>
        jet C n U (P.leaf s x) b) 2 (P.slab.leaves.measure s) ≤
          ENNReal.ofReal CH * (ENNReal.ofReal (k b) * R) :=
    ((h.scalar s).second _ (hr b).smooth (hr b).six (hr b).first
      ⟨hc b,(hl b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)⟩).trans
        (mul_le_mul_right (hl b) _)
  have he : P.slab.leaves.slice 2 (jet C (n + 2) U) s =
      levelSize C (P.slab.level s) 2 (jet C 2 (jet C n U)) :=
    congrArg (fun u => eLpNorm u 2 (P.slab.leaves.measure s)) (funext fun x => by
      rw [add_comm]
      exact jet_add C 2 n (P.leaf s x))
  rw [he]
  refine (level_le_entries C (P.slab.level s) (by norm_num) hj _).trans ?_
  calc _ ≤ ∑ b, ENNReal.ofReal CH * (ENNReal.ofReal (k b) * R) :=
        Finset.sum_le_sum fun b _ => (congrArg (fun u => eLpNorm u 2 (P.slab.leaves.measure s))
          (funext fun x => (second_restrict C (P.slab.level s) (hj b) x).symm)).trans_le (hs b)
    _ = ENNReal.ofReal (CH * ∑ b, k b) * R := by
        rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc,ENNReal.ofReal_mul hH,
          ENNReal.ofReal_sum_of_nonneg fun b _ => (hk b).nonneg]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN hH)) R

/-- The bound of a represented array `d^n U` on a cap. -/
theorem represented_slice (hQ : Represented Q N fun x => U (P.leaf s x))
    (hm : ∀ F ∈ Q, AEStronglyMeasurable F (P.slab.leaves.measure s) ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) :
    P.slab.leaves.slice 2 U s ≤ ENNReal.ofReal N * R :=
  hQ.norm_le (by norm_num) id (fun F hF => (hm F hF).1) fun F hF => (hm F hF).2

variable (P B) in
/-- The `TA` row on a cap. -/
theorem rate_word_cap (s : P.J) (j : ℕ) : Represented (capQuadratic P B s j ∪
    (capEntries P s (j + 1) (timeArray C) ∪ capEntries P s j (curvatureField C)))
      (3 ^ j * 2 ^ j * (18 * 17)) fun x => jet C j (spaceRate C) (P.leaf s x) := by
  have h := (rate_word_represented C B j).restrict (P.leaf s)
  rwa [image_union,image_union,← capQuadratic_eq,image_entries (timeArray_smooth C),
    image_entries (curvature_smooth C)] at h

end Cap

end Curvature.Recovery.CapProducts
