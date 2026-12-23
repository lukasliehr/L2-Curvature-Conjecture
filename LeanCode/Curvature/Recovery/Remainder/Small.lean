import Curvature.Recovery.Order.SpatialEndpoints

/-!
# Products of jets with a common bound on the leaves

Tools for `st:fd175-2:w-hessian` and `st:a25-temporal-remainder:slice`. A pointwise quantity on the
leaves of all data with fixed parameters is small, if it has a measurable majorant with a uniform
bound of its norms. This property passes to sums and to pointwise smaller quantities. By the ordered
product rule the jets of an array of products are small as soon as all the products of jets with the
same total order are small.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery.SpatialLeaf

open DivCurl (arrayNorm arrayNorm_nonneg)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ} {κ κ' κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ] [Fintype κ']
  [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]

/-- The quantity `f` has a measurable majorant whose norms in `L^p` of the leaves are `≲ G`. -/
def Small (p : ℝ≥0∞) (G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞)
    (f : (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞) : Prop :=
  ∃ g, Regular g ∧ f ≲ g ∧ size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) p g ≲ G

namespace Small

variable {p : ℝ≥0∞} {G G' : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
  {f f₁ f₂ g : (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞}

theorem mono (h : Small p G g) (hf : f ≲ g) : Small p G f := by
  obtain ⟨w,hw,h₁,h₂⟩ := h
  exact ⟨w,hw,hf.trans h₁,h₂⟩

theorem congr (h : Small p G g) (hf : ∀ z, f z = g z) : Small p G f :=
  h.mono (.of_le fun z => (hf z).le)

/-- A factor one can be dropped. -/
theorem bare (h : Small p G fun z => 1 * f z) : Small p G f := h.congr fun _ => (one_mul _).symm

theorem weaken (h : Small p G f) (hG : G ≲ G') : Small p G' f := by
  obtain ⟨w,hw,h₁,h₂⟩ := h
  exact ⟨w,hw,h₁,h₂.trans hG⟩

theorem of_size (hf : Regular f)
    (h : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) p f ≲ G) : Small p G f :=
  ⟨f,hf,.refl f,h⟩

theorem size_le (h : Small p G f) :
    size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) p f ≲ G := by
  obtain ⟨w,hw,h₁,h₂⟩ := h
  exact (Leafwise.size_mono hw h₁ p).trans h₂

theorem add (hp : 1 ≤ p) (h₁ : Small p G f₁) (h₂ : Small p G f₂) :
    Small p G fun z => f₁ z + f₂ z := by
  obtain ⟨w₁,r₁,d₁,s₁⟩ := h₁
  obtain ⟨w₂,r₂,d₂,s₂⟩ := h₂
  exact ⟨_,r₁.add r₂,d₁.add_add d₂,Leafwise.size_add hp r₁ r₂ s₁ s₂⟩

theorem zero (p : ℝ≥0∞) (G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) : Small p G fun _ => 0 :=
  ⟨fun _ => 0,fun _ => measurable_const,.refl _,.of_le fun x => by
    have h : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) p (fun _ => 0) x = 0 :=
      eLpNorm_zero' (α := x.leaf) (ε := ℝ≥0∞)
    exact h.trans_le zero_le⟩

theorem sum {ι : Type*} (hp : 1 ≤ p) (s : Finset ι)
    {F : ι → (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞}
    (h : ∀ i ∈ s, Small p G (F i)) : Small p G fun z => ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero p G).congr fun z => Finset.sum_empty
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add hp
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).congr fun z => ?_
    rw [Finset.sum_insert ha]

end Small

/-! ### Comparison of jets -/

section Compare

variable {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ}
  {W : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₁ → ℝ} {d e : ℕ}

theorem jetLength_grad (i : ℕ) (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ) :
    jetLength i (fun x => grad x.C (U x)) = jetLength (i + 1) U := by
  funext ⟨x,y⟩
  rw [jetLength_eq,jetLength_eq,jet_gradient]

theorem jetLength_jet (i r : ℕ) (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ) :
    jetLength i (fun x => jet x.C r (U x)) = jetLength (i + r) U := by
  funext ⟨x,y⟩
  rw [jetLength_eq,jetLength_eq,jet_add]

theorem jetLength_tensor (hU : ∀ x, SmoothArray x.I (U x)) (hV : ∀ x, SmoothArray x.I (V x))
    (i : ℕ) : jetLength i (fun x => tensorField (U x) (V x)) ≲ quadratic i U V :=
  .of_real (3 ^ i * (Fintype.card κ * Fintype.card κ') * 2 ^ i : ℕ) fun z => by
    obtain ⟨x,y⟩ := z
    rw [jetLength_eq,quadratic_eq,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (jet_tensor x.C (hU x) (hV x) i (x.map y))

theorem jetLength_joined (i : ℕ) (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ) (z) :
    jetLength i (fun x => joined (U x) (V x)) z ≤ jetLength i U z + jetLength i V z ∧
      jetLength i U z ≤ jetLength i (fun x => joined (U x) (V x)) z ∧
        jetLength i V z ≤ jetLength i (fun x => joined (U x) (V x)) z := by
  obtain ⟨x,y⟩ := z
  obtain ⟨h₁,h₂,h₃⟩ := x.jet_joined (U x) (V x) i (x.map y)
  rw [jetLength_eq,jetLength_eq,jetLength_eq,← ENNReal.ofReal_add (arrayNorm_nonneg _)
    (arrayNorm_nonneg _)]
  exact ⟨ENNReal.ofReal_le_ofReal h₁,ENNReal.ofReal_le_ofReal h₂,ENNReal.ofReal_le_ofReal h₃⟩

theorem jetLength_linear (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (hU : ∀ x, SmoothArray x.I (U x)) (i : ℕ) :
    jetLength i (fun x q => Φ (U x q)) ≲ jetLength i U :=
  jetLength_row (linearBound Φ) fun x q => words_linear_le x.C _ Φ (hU x) q

/-- The smooth arrays `U` whose jets of every order `i` are bounded by the jets of `V` of the order
`i + d`, with constants that depend only on the parameters. -/
structure Below (d : ℕ) (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ) : Prop where
  smooth : ∀ x, SmoothArray x.I (U x)
  le : ∀ i, jetLength i U ≲ jetLength (i + d) V

namespace Below

theorem refl (hU : ∀ x, SmoothArray x.I (U x)) : Below 0 U U := ⟨hU,fun _ => .refl _⟩

theorem trans (h : Below 0 U V) (h' : Below d V W) : Below d U W :=
  ⟨h.smooth,fun i => (h.le i).trans (h'.le i)⟩

theorem linear (Φ : (κ → ℝ) →ₗ[ℝ] κ₂ → ℝ) (h : Below d U V) :
    Below d (fun x q => Φ (U x q)) V :=
  ⟨fun x => linear_smooth Φ (h.smooth x),fun i => (jetLength_linear Φ h.smooth i).trans (h.le i)⟩

theorem joined (h : Below d U W) (h' : Below d V W) :
    Below d (fun x => Recovery.joined (U x) (V x)) W :=
  ⟨fun x => (h.smooth x).joined (h'.smooth x),fun i =>
    .le_of (fun z => (jetLength_joined i U V z).1) ((h.le i).add (h'.le i))⟩

theorem left (hU : ∀ x, SmoothArray x.I (U x))
    (V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ) :
    Below 0 U fun x => Recovery.joined (U x) (V x) :=
  ⟨hU,fun i => .of_le fun z => (jetLength_joined i U V z).2.1⟩

theorem right (hV : ∀ x, SmoothArray x.I (V x))
    (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ) :
    Below 0 V fun x => Recovery.joined (U x) (V x) :=
  ⟨hV,fun i => .of_le fun z => (jetLength_joined i U V z).2.2⟩

theorem grad (h : Below d U V) (h' : ∀ i, jetLength (i + 1 + d) V ≲ jetLength (i + e) W) :
    Below e (fun x => Recovery.grad x.C (U x)) W :=
  ⟨fun x => (h.smooth x).grad,fun i => by
    rw [jetLength_grad]
    exact (h.le (i + 1)).trans (h' i)⟩

theorem jet (r : ℕ) (h : Below d U V)
    (h' : ∀ i, jetLength (i + r + d) V ≲ jetLength (i + e) W) :
    Below e (fun x => Recovery.jet x.C r (U x)) W :=
  ⟨fun x => (h.smooth x).jet r,fun i => by
    rw [jetLength_jet]
    exact (h.le (i + r)).trans (h' i)⟩

end Below

end Compare

/-! ### Jets of products -/

namespace Small

variable {p : ℝ≥0∞} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
  {f : (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞} {i d₁ d₂ d₃ d₄ : ℕ}
  {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ}

theorem below (hU : Below d₁ U V) (h : Small p G fun z => f z * jetLength (i + d₁) V z) :
    Small p G fun z => f z * jetLength i U z := h.mono ((Dominated.refl f).mul (hU.le i))

theorem linear (hU : ∀ x, SmoothArray x.I (U x)) (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ)
    (h : Small p G fun z => f z * jetLength i U z) :
    Small p G fun z => f z * jetLength i (fun x q => Φ (U x q)) z :=
  h.mono ((Dominated.refl f).mul (jetLength_linear Φ hU i))

variable (hp : 1 ≤ p)
include hp

theorem joined (h : Small p G fun z => f z * jetLength i U z)
    (h' : Small p G fun z => f z * jetLength i V z) :
    Small p G fun z => f z * jetLength i (fun x => Recovery.joined (U x) (V x)) z :=
  (h.add hp h').mono (.of_le fun z => (mul_le_mul_right (jetLength_joined i U V z).1 _).trans_eq
    (mul_add _ _ _))

theorem plus {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) (hV : ∀ x, SmoothArray x.I (V x))
    (h : Small p G fun z => f z * jetLength i U z)
    (h' : Small p G fun z => f z * jetLength i V z) :
    Small p G fun z => f z * jetLength i (fun x q => U x q + V x q) z := by
  let Φ : (κ ⊕ κ → ℝ) →ₗ[ℝ] κ → ℝ := LinearMap.funLeft ℝ ℝ Sum.inl + LinearMap.funLeft ℝ ℝ Sum.inr
  have he : (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) q => U x q + V x q) =
      fun x q => Φ (Recovery.joined (U x) (V x) q) := rfl
  rw [he]
  exact linear (fun x => (hU x).joined (hV x)) Φ (joined hp h h')

variable {X₁ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₁ → ℝ}
  {X₂ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₂ → ℝ}
  {X₃ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₃ → ℝ}
  {X₄ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₄ → ℝ}

/-- The jets of the products of two arrays. -/
theorem two (hU : Below d₁ U X₁) (hV : Below d₂ V X₂)
    (h : ∀ r s, r + s = i →
      Small p G fun z => f z * (jetLength (r + d₁) X₁ z * jetLength (s + d₂) X₂ z)) :
    Small p G fun z => f z * jetLength i (fun x => tensorField (U x) (V x)) z := by
  refine Small.mono (g := fun z => ∑ e ∈ Finset.antidiagonal i,
    f z * (jetLength e.1 U z * jetLength e.2 V z)) (sum hp _ fun e he => ?_)
      (((Dominated.refl f).mul (jetLength_tensor hU.smooth hV.smooth i)).trans
        (.of_le fun z => (Finset.mul_sum _ _ _).le))
  exact (h e.1 e.2 (Finset.mem_antidiagonal.mp he)).mono
    ((Dominated.refl f).mul ((hU.le e.1).mul (hV.le e.2)))

variable {τ₁ τ₂ τ₃ τ₄ : Type*} [Fintype τ₁] [Fintype τ₂] [Fintype τ₃] [Fintype τ₄]
  {U₁ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → τ₁ → ℝ}
  {U₂ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → τ₂ → ℝ}
  {U₃ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → τ₃ → ℝ}
  {U₄ : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → τ₄ → ℝ}

/-- The jets of the products of three arrays. -/
theorem three (h₁ : Below d₁ U₁ X₁) (h₂ : Below d₂ U₂ X₂) (h₃ : Below d₃ U₃ X₃)
    (h : ∀ r s t, r + s + t = i → Small p G fun z => f z * (jetLength (r + d₁) X₁ z *
      (jetLength (s + d₂) X₂ z * jetLength (t + d₃) X₃ z))) :
    Small p G fun z => f z * jetLength i
      (fun x => tensorField (U₁ x) (tensorField (U₂ x) (U₃ x))) z := by
  refine two hp h₁ (.refl fun x => (h₂.smooth x).tensor (h₃.smooth x)) fun r s hr => ?_
  have h' := two hp (i := s) (f := fun z => f z * jetLength (r + d₁) X₁ z) h₂ h₃ fun s' t hs =>
    (h r s' t (by omega)).congr fun z => mul_assoc _ _ _
  exact h'.congr fun z => (mul_assoc _ _ _).symm

/-- The jets of the products of four arrays. -/
theorem four (h₁ : Below d₁ U₁ X₁) (h₂ : Below d₂ U₂ X₂) (h₃ : Below d₃ U₃ X₃)
    (h₄ : Below d₄ U₄ X₄)
    (h : ∀ r s t k, r + s + t + k = i → Small p G fun z => f z * (jetLength (r + d₁) X₁ z *
      (jetLength (s + d₂) X₂ z * (jetLength (t + d₃) X₃ z * jetLength (k + d₄) X₄ z)))) :
    Small p G fun z => f z * jetLength i
      (fun x => tensorField (U₁ x) (tensorField (U₂ x) (tensorField (U₃ x) (U₄ x)))) z := by
  refine two hp h₁ (.refl fun x => (h₂.smooth x).tensor ((h₃.smooth x).tensor (h₄.smooth x)))
    fun r s hr => ?_
  have h' := three hp (i := s) (f := fun z => f z * jetLength (r + d₁) X₁ z) h₂ h₃ h₄
    fun s' t k hs => (h r s' t k (by omega)).congr fun z => mul_assoc _ _ _
  exact h'.congr fun z => (mul_assoc _ _ _).symm

end Small

end Curvature.Recovery.SpatialLeaf
