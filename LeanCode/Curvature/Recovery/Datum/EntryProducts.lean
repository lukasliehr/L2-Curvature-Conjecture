import Curvature.Recovery.Datum.CapProduct
import Curvature.Recovery.Datum.TimeNorms
import Curvature.Recovery.MixedProduct

/-!
# Products of scalar factors in the spacetime norm

The common part of Lemmas `st:fd178-1:higher` and `st:fd178-1:quadratic-T`. Scalar factors are
compared with the lengths of the jets of arrays. If the reciprocals of the spatial exponents add up
to `1/2`, if one time exponent may be `2` and the others are `∞`, and if the orders of the budgets
add up to at most `m`, then the norm in `L²(dV)` of a product of `b` factors is at most
`C η^(b-1) X_m` by the mixed product estimate and the cap product estimate.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Pointwise Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m : ℕ} {ι : Type*} [Fintype ι]

theorem leaves_borel (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.leaves.Borel :=
  x.P.slab.borel.cut x.K.subset

/-! ### Lengths of jets -/

/-- The length of `d^r U` at a point. -/
def entryLength (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ) (r : ℕ)
    (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : x.M) : ℝ := arrayNorm (jet x.C r (U x) y)

/-- A bound in a mixed norm for a nonnegative Borel function on each slab. -/
structure LengthBound (q p : ℝ≥0∞) (L : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ)
    (f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞) : Prop where
  measurable : ∀ x, Measurable (L x)
  nonneg : ∀ x y, 0 ≤ L x y
  bound : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed q p (single (L x))) ≲ f

variable {p q : ℝ≥0∞} {r : ℕ} {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ}
  {f f' : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞}

theorem LengthBound.weaken {L : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ}
    (h : LengthBound q p L f) (hf : ∀ x, f x ≤ f' x) : LengthBound q p L f' :=
  ⟨h.measurable,h.nonneg,h.bound.le_right hf⟩

theorem TimeBound.length (hU : ∀ x, SmoothArray x.I (U x)) (h : TimeBound q p r U f) :
    LengthBound q p (entryLength U r) f where
  measurable x := measurable_length ((hU x).jet r).measurable
  nonneg _ _ := arrayNorm_nonneg _
  bound := .le_of (fun x => le_of_eq (congrArg (fun F => eLpNorm F q _) (funext fun s =>
    eLpNorm_congr_norm_ae (.of_forall fun y => by
      rw [single_length,entryLength,norm_abs_eq_norm])))) h

/-! ### The product -/

/-- The mixed product estimate for scalar factors on one slab. The lapse is at most `1`, and the
time interval has length at most `1`. -/
theorem scalar_products (x : ForcingModel.{u₁,u₂,u₃} κ m) {b : ℕ} (hb : 1 ≤ b)
    {P Q : Fin b → ℝ≥0∞} {L : Fin b → x.M → ℝ} (hL : ∀ k, Measurable (L k))
    (hP : ∑ k, (P k)⁻¹ = 2⁻¹) (hQ : ∀ k, Q k = 2 ∨ Q k = ⊤)
    (hQ₁ : ∀ k l, Q k = 2 → Q l = 2 → k = l) {F : x.M → ℝ} (hF : ∀ y, |F y| ≤ ∏ k, |L k y|) :
    x.leaves.bulk (single F) ≤ ∏ k, x.leaves.mixed (Q k) (P k) (single (L k)) := by
  haveI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have h₁ := (x.leaves.bulk_bounds (fun s y => x.P.lapse_range _) (single F)).2
  rw [Real.sqrt_one,ENNReal.ofReal_one,one_mul] at h₁
  have h₂ := Leaves.mixed_products (V := single F) (c := 1) x.leaves_borel
    (U := fun k => single (L k)) (P := P) (q := Q) (p := 2)
    (fun k => measurable_pi_iff.mpr fun _ => hL k) hP.symm hQ hQ₁ zero_le_one fun s y => by
      simp only [single_length,one_mul]
      exact hF _
  refine h₁.trans ?_
  by_cases hc : ∃ k, Q k = 2
  · refine (h₂.1 hc).trans_eq ?_
    rw [ENNReal.ofReal_one,one_mul]
  · refine (h₂.2 hc).trans ?_
    rw [ENNReal.ofReal_one,one_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one x.width_le (by norm_num))

/-- The mixed product estimate for two scalar factors on one slab. -/
theorem scalar_pair (x : ForcingModel.{u₁,u₂,u₃} κ m) {p₁ p₂ q₁ q₂ : ℝ≥0∞} {f g : x.M → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hp : p₁⁻¹ + p₂⁻¹ = 2⁻¹) (hq₁ : q₁ = 2 ∨ q₁ = ⊤)
    (hq₂ : q₂ = 2 ∨ q₂ = ⊤) (hq : ¬(q₁ = 2 ∧ q₂ = 2)) :
    x.leaves.bulk (single fun y => f y * g y) ≤
      x.leaves.mixed q₁ p₁ (single f) * x.leaves.mixed q₂ p₂ (single g) := by
  have h := x.scalar_products (b := 2) one_le_two (P := ![p₁,p₂]) (Q := ![q₁,q₂]) (L := ![f,g])
    (Fin.forall_fin_two.mpr ⟨hf,hg⟩) (by simpa [Fin.sum_univ_two] using hp)
    (Fin.forall_fin_two.mpr ⟨hq₁,hq₂⟩) (fun k l hk hl => by
      fin_cases k <;> fin_cases l
      exacts [rfl,(hq ⟨hk,hl⟩).elim,(hq ⟨hl,hk⟩).elim,rfl])
    (F := fun y => f y * g y) fun y => by
      rw [Fin.prod_univ_two,abs_mul]
      exact le_rfl
  rwa [Fin.prod_univ_two] at h

/-- The mixed product estimate and the cap product estimate for `b` lengths. -/
theorem bulk_products {b : ℕ} (hb : 1 ≤ b) {P Q : Fin b → ℝ≥0∞} {i : Fin b → ℕ}
    {L : Fin b → ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ} (hP : ∑ k, (P k)⁻¹ = 2⁻¹)
    (hQ : ∀ k, Q k = 2 ∨ Q k = ⊤) (hQ₁ : ∀ k l, Q k = 2 → Q l = 2 → k = l) (hi : ∑ k, i k ≤ m)
    (h : ∀ k, LengthBound (Q k) (P k) (L k) fun x => x.X' (i k)) :
    (fun z : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, {F : x.M → ℝ // ∀ y, |F y| ≤ ∏ k, L k x y} =>
      z.1.leaves.bulk (single z.2.1)) ≲ fun z => z.1.eta ^ (b - 1) * z.1.X' m := by
  refine .le_of (fun z => ?_) (X_product (κ := κ) (m := m)
    (π := fun z : Σ x : ForcingModel.{u₁,u₂,u₃} κ m,
      {F : x.M → ℝ // ∀ y, |F y| ≤ ∏ k, L k x y} => z.1) le_rfl hb hi
    (a := fun k z => z.1.leaves.mixed (Q k) (P k) (single (L k z.1))) fun k => ?_)
  · exact z.1.scalar_products hb (fun k => (h k).measurable z.1) hP hQ hQ₁ fun y => by
      simp only [fun k => abs_of_nonneg ((h k).nonneg z.1 y)]
      exact z.2.2 y
  · obtain ⟨c,-,hc⟩ := (h k).bound.bound
    exact .of_real c fun z => hc z.1

/-! ### Sets of products -/

/-- The bound `C η X_m` in `L²(dV)` for the members of a set of functions on each slab. -/
def ProductBound (S : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ x, ∀ F ∈ S x,
    x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.X' m)

namespace ProductBound

variable {S S' : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)}

theorem mono (h : ProductBound S) (hS : ∀ x, S' x ⊆ S x) : ProductBound S' := by
  obtain ⟨c,h₁,hc⟩ := h
  exact ⟨c,h₁,fun x F hF => hc x F (hS x hF)⟩

/-- One constant serves finitely many sets. -/
theorem iUnion {α : Type*} [Finite α] {S : α → ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)}
    (h : ∀ a, ProductBound (S a)) : ProductBound fun x => ⋃ a, S a x := by
  choose c h₁ hc using h
  obtain ⟨c₀,hc₀⟩ := Finite.exists_le c
  refine ⟨max 1 c₀,le_max_left _ _,fun x F hF => ?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hF
  exact (hc a x F ha).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((hc₀ a).trans (le_max_right _ _))) _)

theorem union (h : ProductBound S) (h' : ProductBound S') :
    ProductBound fun x => S x ∪ S' x :=
  (iUnion (S := fun a : Bool => if a then S else S') fun a => by cases a <;> assumption).mono
    fun x => union_subset (subset_iUnion_of_subset true subset_rfl)
      (subset_iUnion_of_subset false subset_rfl)

/-- Products of at least two factors, from the bounds of their lengths. -/
theorem of_lengths {b : ℕ} (hb : 2 ≤ b) {P Q : Fin b → ℝ≥0∞} {i : Fin b → ℕ}
    {L : Fin b → ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ} (hP : ∑ k, (P k)⁻¹ = 2⁻¹)
    (hQ : ∀ k, Q k = 2 ∨ Q k = ⊤) (hQ₁ : ∀ k l, Q k = 2 → Q l = 2 → k = l) (hi : ∑ k, i k ≤ m)
    (h : ∀ k, LengthBound (Q k) (P k) (L k) fun x => x.X' (i k))
    (hS : ∀ x, ∀ F ∈ S x, ∀ y, |F y| ≤ ∏ k, L k x y) : ProductBound S := by
  obtain ⟨c,h₁,hc⟩ := (bulk_products (one_le_two.trans hb) hP hQ hQ₁ hi h).bound
  refine ⟨c,h₁,fun x F hF => (hc ⟨x,F,hS x F hF⟩).trans (mul_le_mul_right ?_ _)⟩
  exact mul_le_mul_left (pow_le_of_le_one zero_le x.eta_le_one (by omega)) _

/-- Products of two factors. -/
theorem pair {S₁ S₂ : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)}
    {L₁ L₂ : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ} {p₁ p₂ q₁ q₂ : ℝ≥0∞} {i₁ i₂ : ℕ}
    (hp : p₁⁻¹ + p₂⁻¹ = 2⁻¹) (hq₁ : q₁ = 2 ∨ q₁ = ⊤) (hq₂ : q₂ = 2 ∨ q₂ = ⊤)
    (hq : ¬(q₁ = 2 ∧ q₂ = 2)) (hi : i₁ + i₂ ≤ m) (h₁ : LengthBound q₁ p₁ L₁ fun x => x.X' i₁)
    (h₂ : LengthBound q₂ p₂ L₂ fun x => x.X' i₂) (hS₁ : ∀ x, ∀ F ∈ S₁ x, ∀ y, |F y| ≤ L₁ x y)
    (hS₂ : ∀ x, ∀ F ∈ S₂ x, ∀ y, |F y| ≤ L₂ x y) : ProductBound fun x => S₁ x * S₂ x := by
  refine of_lengths (b := 2) le_rfl (P := ![p₁,p₂]) (Q := ![q₁,q₂]) (i := ![i₁,i₂])
    (L := ![L₁,L₂]) (by simpa [Fin.sum_univ_two] using hp) (Fin.forall_fin_two.mpr ⟨hq₁,hq₂⟩)
    ?_ (by simpa [Fin.sum_univ_two] using hi) (Fin.forall_fin_two.mpr ⟨h₁,h₂⟩) ?_
  · intro k l hk hl
    fin_cases k <;> fin_cases l
    exacts [rfl,(hq ⟨hk,hl⟩).elim,(hq ⟨hl,hk⟩).elim,rfl]
  · rintro x _ ⟨u,hu,v,hv,rfl⟩ y
    rw [Fin.prod_univ_two]
    change |u y * v y| ≤ L₁ x y * L₂ x y
    rw [abs_mul]
    exact mul_le_mul (hS₁ x u hu y) (hS₂ x v hv y) (abs_nonneg _) (h₁.nonneg x y)

end ProductBound

end Curvature.Recovery.ForcingModel
