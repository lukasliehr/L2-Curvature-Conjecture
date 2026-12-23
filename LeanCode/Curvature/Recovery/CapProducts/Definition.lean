import Curvature.Recovery.CapProducts.Families
import Curvature.Recovery.CapSetting
import Curvature.Recovery.Order.LeafArrays

/-!
# Cap product families and jet bounds

Definition `st:fd177-1:products`. The four arrays `(X₁,X₂,X₃,X₄) = (A,A₀,dB,TB)` of independent
lowered entries form one array with tagged labels. Its differentiated entries are the families
`U_p` of weight `p+1`. The entries of the differentiated arrays `(𝐑,TA)`, or of any smooth array on
the cap, are the families `P_p` of weight `p+2`. The class `𝒬_j(P)` consists of the products of
weight `j+2` with at least two factors and at most one factor `P`. The definitions use the frame
of the cap. For arrays of the slab the classes are the restrictions of the corresponding classes
of the slab, whose words are those of the slab frame. A representation with a coefficient budget
is `Represented`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Level Mat Setting Skew lower sign sign_mul)
open Connection.Words (composite composite_restrict)
open Harmonic (X)
open LapseWords (dW)
open Strategy (Pair)

/-! ### Entries with the first index raised -/

/-- An entry with the first index raised is recovered from the independent lowered entries by skew
symmetry and the constant matrix `diag(-1,1,1,1)`. -/
theorem raised_entry {A : Mat} (h : Skew A) (α β : Fin 4) :
    A α β = if α < β then sign α * lower A α β else
      if β < α then -(sign α * lower A β α) else 0 := by
  have hl : A α β = sign α * lower A α β := by
    rw [lower,Matrix.of_apply,← mul_assoc,sign_mul,one_mul]
  rcases lt_trichotomy α β with hαβ | rfl | hαβ
  · rw [if_pos hαβ,hl]
  · have h₀ : lower A α α = 0 := by linarith only [h α α]
    rw [if_neg (lt_irrefl α),if_neg (lt_irrefl α),hl,h₀,mul_zero]
  · rw [if_neg hαβ.not_gt,if_pos hαβ,hl,h α β,mul_neg]

theorem abs_sign (α : Fin 4) : |sign α| = 1 := by
  rw [sign]
  split_ifs <;> simp

/-- A mixed entry has the budget one over the independent lowered entries. -/
theorem mixed_combo {Z : Type*} {U : Z → Mat} (h : ∀ z, Skew (U z)) {S : Set (Z → ℝ)}
    (hS : ∀ a : Pair, (fun z => lower (U z) a.val.1 a.val.2) ∈ S) (α β : Fin 4) :
    Combo S 1 fun z => U z α β := by
  rcases lt_trichotomy α β with hαβ | rfl | hαβ
  · have hc := (Combo.of_mem (hS ⟨(α,β),hαβ⟩)).smul (sign α)
    rw [abs_sign,one_mul] at hc
    have he : (fun z => U z α β) = sign α • fun z => lower (U z) α β := funext fun z => by
      rw [raised_entry (h z) α β,if_pos hαβ]
      rfl
    rw [he]
    exact hc
  · have he : (fun z => U z α α) = 0 := funext fun z => by
      rw [raised_entry (h z) α α,if_neg (lt_irrefl α),if_neg (lt_irrefl α)]
      rfl
    rw [he]
    exact Combo.zero zero_le_one
  · have hc := ((Combo.of_mem (hS ⟨(β,α),hαβ⟩)).smul (sign α)).neg
    rw [abs_sign,one_mul] at hc
    have he : (fun z => U z α β) = -(sign α • fun z => lower (U z) β α) := funext fun z => by
      rw [raised_entry (h z) α β,if_neg hαβ.not_gt,if_pos hαβ]
      rfl
    rw [he]
    exact hc

/-! ### Restriction to a level -/

section Level

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ κ' : Type*} {p l r w : ℕ}

/-- The spatial frame vectors on the slab. -/
abbrev slabFrame (i : Fin 3) (p : M) : TangentSpace I p := C.e i.succ p

theorem slabFrame_smooth (i : Fin 3) : SmoothField I (slabFrame C i) := C.smooth i.succ

theorem frameJet_slab (p : ℕ) (U : M → κ → ℝ) : frameJet I (slabFrame C) p U = jet C p U :=
  funext fun q => funext fun a => (jet_apply C p q a.1 a.2).symm

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M} (L : Level I J t s j)
  {U : M → κ → ℝ} {Φ : M → κ → ℝ} {P : M → κ' → ℝ}
include L

theorem frameJet_restrict (hU : SmoothArray I U) (p : ℕ) (x : N) :
    frameJet J (C.leafE J j) p (fun y => U (j y)) x = jet C p U (j x) :=
  funext fun a => (composite_restrict C L _ (hU a.2) x).trans (jet_apply C p (j x) a.1 a.2).symm

theorem entries_restrict (hU : SmoothArray I U) : entries J (C.leafE J j) p (fun x => U (j x)) =
    (fun u => u ∘ j) '' entries I (slabFrame C) p U := by
  ext f
  simp only [mem_entries,mem_image]
  constructor
  · rintro ⟨W,b,h,rfl⟩
    exact ⟨_,⟨W,b,h,rfl⟩,(funext fun x => (composite_restrict C L W (hU b) x).symm)⟩
  · rintro ⟨_,⟨W,b,h,rfl⟩,rfl⟩
    exact ⟨W,b,h,funext fun x => (composite_restrict C L W (hU b) x).symm⟩

theorem family_restrict (hΦ : SmoothArray I Φ) (hP : SmoothArray I P) (y : Factor) :
    y.family J (C.leafE J j) (fun x => Φ (j x)) (fun x => P (j x)) =
      (fun u => u ∘ j) '' y.family I (slabFrame C) Φ P := by
  rw [Factor.family,Factor.family]
  split_ifs
  · exact entries_restrict C L hP
  · exact entries_restrict C L hΦ

theorem products_restrict (hΦ : SmoothArray I Φ) (hP : SmoothArray I P) :
    products J (C.leafE J j) (fun x => Φ (j x)) (fun x => P (j x)) l r w =
      (fun u => u ∘ j) '' products I (slabFrame C) Φ P l r w := by
  ext F
  constructor
  · rintro ⟨y,u,hu,hw,hs,rfl⟩
    simp only [family_restrict C L hΦ hP] at hu
    choose v hv hvu using hu
    refine ⟨_,⟨y,v,hv,hw,hs,rfl⟩,funext fun x => Finset.prod_congr rfl fun a _ => ?_⟩
    exact congrFun (hvu a) x
  · rintro ⟨_,⟨y,u,hu,hw,hs,rfl⟩,rfl⟩
    refine ⟨y,fun a => u a ∘ j,fun a => ?_,hw,hs,rfl⟩
    rw [family_restrict C L hΦ hP]
    exact ⟨u a,hu a,rfl⟩

end Level

/-! ### The arrays and the classes -/

section Classes

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] (J : ModelWithCorners ℝ E K)
  (e : Fin 3 → ∀ p : N, TangentSpace J p) {κ κ' : Type*}

/-- The products of weight `j+2` with at least two factors and at most one factor `P`. -/
def quadratic (Φ : N → κ → ℝ) (P : N → κ' → ℝ) (j : ℕ) : Set (N → ℝ) :=
  {F | ∃ l, 2 ≤ l ∧ F ∈ products J e Φ P l 1 (j + 2)}

variable {J e} {Φ : N → κ → ℝ} {P : N → κ' → ℝ} {F : N → ℝ} {l r j : ℕ}

theorem mem_quadratic (h : F ∈ products J e Φ P l r (j + 2)) (hl : 2 ≤ l) (hr : r ≤ 1) :
    F ∈ quadratic J e Φ P j := ⟨l,hl,products_mono h hr⟩

theorem quadratic_smooth [IsManifold J ∞ N] (he : ∀ i, SmoothField J (e i))
    (hΦ : ∀ b, SmoothScalar J fun x => Φ x b) (hP : ∀ b, SmoothScalar J fun x => P x b) :
    ∀ F ∈ quadratic J e Φ P j, SmoothScalar J F := by
  rintro F ⟨l,-,hF⟩
  exact products_smooth he hΦ hP F hF

end Classes

section Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

/-- `X₁ = A` -/
abbrev spaceArray : M → Fin 3 × Pair → ℝ := upper C.spatialA
/-- `X₂ = A₀` -/
abbrev timeArray : M → Unit × Pair → ℝ := upper fun _ => C.A 0
/-- `X₃ = f = dB` -/
abbrev gradArray : M → Fin 3 × Fin 3 × Pair → ℝ := grad C (upper B.B)
/-- `X₄ = V = TB` -/
abbrev rateArray : M → Fin 3 × Pair → ℝ := time C (upper B.B)
/-- The time derivative `TA` of the spatial connection. -/
abbrev spaceRate : M → Fin 3 × Pair → ℝ := time C (upper C.spatialA)

/-- The labels of the entries of `(A,A₀,dB,TB)`, tagged by the array. -/
abbrev Label := (Fin 3 × Pair) ⊕ (Unit × Pair) ⊕ (Fin 3 × Fin 3 × Pair) ⊕ (Fin 3 × Pair)

/-- The array `(X₁,X₂,X₃,X₄) = (A,A₀,dB,TB)`. -/
def connectionArray : M → Label → ℝ :=
  joined (spaceArray C) (joined (timeArray C) (joined (gradArray C B) (rateArray C B)))

/-- The labels of the entries of `(𝐑,TA)`. -/
abbrev SourceLabel := ((Fin 4 × Fin 4) × Fin 4 × Fin 4) ⊕ (Fin 3 × Pair)

/-- The array `(𝐑,TA)`. -/
def sourceArray : M → SourceLabel → ℝ := joined (curvatureField C) (spaceRate C)

theorem spaceArray_smooth : SmoothArray I (spaceArray C) := fun a =>
  (SmoothScalar.constant (sign a.2.val.1)).mul (C.smooth_A a.1.succ a.2.val.1 a.2.val.2)

theorem timeArray_smooth : SmoothArray I (timeArray C) := fun a =>
  (SmoothScalar.constant (sign a.2.val.1)).mul (C.smooth_A 0 a.2.val.1 a.2.val.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem potential_smooth : SmoothArray I (upper B.B) := fun a =>
  (SmoothScalar.constant (sign a.2.val.1)).mul (B.smooth a.1 a.2.val.1 a.2.val.2)

theorem gradArray_smooth : SmoothArray I (gradArray C B) := (potential_smooth B).grad
theorem rateArray_smooth : SmoothArray I (rateArray C B) := (potential_smooth B).time
theorem spaceRate_smooth : SmoothArray I (spaceRate C) := (spaceArray_smooth C).time
theorem curvature_smooth : SmoothArray I (curvatureField C) := (fields_smooth C).2.2.2.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem joined_smooth {κ κ' : Type*} {U : M → κ → ℝ} {V : M → κ' → ℝ} (hU : SmoothArray I U)
    (hV : SmoothArray I V) : SmoothArray I (joined U V) := fun b => by
  cases b with
  | inl b => exact hU b
  | inr b => exact hV b

theorem connectionArray_smooth : SmoothArray I (connectionArray C B) :=
  joined_smooth (spaceArray_smooth C) (joined_smooth (timeArray_smooth C)
    (joined_smooth (gradArray_smooth C B) (rateArray_smooth C B)))

theorem sourceArray_smooth : SmoothArray I (sourceArray C) :=
  joined_smooth (curvature_smooth C) (spaceRate_smooth C)

variable {C B} {p : ℕ}

local notation "𝓔" => entries I (slabFrame C)

theorem space_entries : 𝓔 p (spaceArray C) ⊆ 𝓔 p (connectionArray C B) := entries_left
theorem time_entries : 𝓔 p (timeArray C) ⊆ 𝓔 p (connectionArray C B) :=
  entries_left.trans entries_right
theorem grad_entries : 𝓔 p (gradArray C B) ⊆ 𝓔 p (connectionArray C B) :=
  entries_left.trans (entries_right.trans entries_right)
theorem rate_entries : 𝓔 p (rateArray C B) ⊆ 𝓔 p (connectionArray C B) :=
  entries_right.trans (entries_right.trans entries_right)
theorem curvature_entries : 𝓔 p (curvatureField C) ⊆ 𝓔 p (sourceArray C) := entries_left
theorem spaceRate_entries : 𝓔 p (spaceRate C) ⊆ 𝓔 p (sourceArray C) := entries_right

end Arrays

/-! ### The families and the sizes on a cap -/

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ) (B : Cartan.Potential I M)
  {κ : Type*} {η L CS CH : ℝ}

/-- The spatial frame of the cap at the time `s`. -/
abbrev capFrame (s : P.J) (i : Fin 3) (x : X) : TangentSpace 𝓘(ℝ,X) x :=
  C.leafE 𝓘(ℝ,X) (P.leaf s) i x

/-- The family `U_p` of the entries of `d^p A`, `d^p A₀`, `d^p dB` and `d^p TB` on a cap. -/
def capU (s : P.J) (p : ℕ) : Set (X → ℝ) :=
  entries 𝓘(ℝ,X) (capFrame P s) p fun x => connectionArray C B (P.leaf s x)

/-- The family `P_p` of the entries of `d^p Z` for a smooth array `Z` on a cap. -/
def capP (s : P.J) (Z : X → κ → ℝ) (p : ℕ) : Set (X → ℝ) := entries 𝓘(ℝ,X) (capFrame P s) p Z

/-- The class `𝒬_j(Z)` on a cap. -/
def capQ (s : P.J) (Z : X → κ → ℝ) (j : ℕ) : Set (X → ℝ) :=
  quadratic 𝓘(ℝ,X) (capFrame P s) (fun x => connectionArray C B (P.leaf s x)) Z j

/-- The class `𝒬_j = 𝒬_j((𝐑,TA))` on a cap. -/
def capQuadratic (s : P.J) (j : ℕ) : Set (X → ℝ) :=
  capQ P B s (fun x => sourceArray C (P.leaf s x)) j

/-- The class `𝒬_j` consists of the restrictions of the corresponding products on the slab. -/
theorem capQuadratic_eq (s : P.J) (j : ℕ) : capQuadratic P B s j = (fun u => u ∘ P.leaf s) ''
    quadratic I (slabFrame C) (connectionArray C B) (sourceArray C) j := by
  have h (l : ℕ) := products_restrict C (P.slab.level s) (l := l) (r := 1) (w := j + 2)
    (connectionArray_smooth C B) (sourceArray_smooth C)
  ext F
  constructor
  · rintro ⟨l,hl,hF⟩
    obtain ⟨u,hu,rfl⟩ := (h l) ▸ hF
    exact ⟨u,⟨l,hl,hu⟩,rfl⟩
  · rintro ⟨u,⟨l,hl,hu⟩,rfl⟩
    exact ⟨l,hl,(h l) ▸ ⟨u,hu,rfl⟩⟩

/-- The size `Y_j = ‖d^j 𝐑‖₂ + ‖d^j TA‖₂ + ∑ ‖d^(j+1) X_i‖₂`. -/
def topSize (j : ℕ) (s : P.J) : ℝ≥0∞ :=
  P.slab.leaves.slice 2 (jet C j (curvatureField C)) s +
    P.slab.leaves.slice 2 (jet C j (spaceRate C)) s +
    (P.slab.leaves.slice 2 (jet C (j + 1) (spaceArray C)) s +
      P.slab.leaves.slice 2 (jet C (j + 1) (timeArray C)) s +
      P.slab.leaves.slice 2 (jet C (j + 1) (gradArray C B)) s +
      P.slab.leaves.slice 2 (jet C (j + 1) (rateArray C B)) s)

/-- The size `W_j = η (D_j + √(D_{j-1} Y_j))`. -/
def productSize (η : ℝ) (j : ℕ) (s : P.J) : ℝ≥0∞ :=
  ENNReal.ofReal η * (P.slab.geometricSize η j s +
    (P.slab.geometricSize η (j - 1) s * topSize P B j s) ^ (1/2:ℝ))

/-- The lower-order estimates at the order `j` with the constant `K`. -/
structure LowerEstimates (K η : ℝ) (j : ℕ) (s : P.J) : Prop where
  space : ∀ i < j, P.slab.leaves.slice 2 (jet C (i + 1) (spaceArray C)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s
  time : ∀ i < j, P.slab.leaves.slice 2 (jet C (i + 1) (timeArray C)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s
  gradient : ∀ i < j, P.slab.leaves.slice 2 (jet C (i + 1) (gradArray C B)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s
  rate : ∀ i < j, P.slab.leaves.slice 2 (jet C (i + 1) (rateArray C B)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s
  curvature : ∀ i < j, P.slab.leaves.slice 2 (jet C i (curvatureField C)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s
  spaceRate : ∀ i < j, P.slab.leaves.slice 2 (jet C i (spaceRate C)) s ≤
    ENNReal.ofReal K * P.slab.geometricSize η i s

variable {P B}

/-- `Y_j` is finite by the memberships (c). -/
theorem topSize_lt_top (h : CapSetting P B η L CS CH) (j : ℕ) (s : P.J) :
    topSize P B j s < ⊤ := by
  have h₀ := h.finite j s
  have h₁ := h.finite_pos j s
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h₀.1,h₀.2.2⟩,ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨(h.finite (j + 1) s).2.1,h₁.1⟩,h₁.2.1⟩,
      h₁.2.2⟩⟩

theorem geometricSize_mono (η : ℝ) (s : P.J) : Monotone fun j => P.slab.geometricSize η j s :=
  fun _ _ h => add_le_add le_rfl (IsRiemannian.intrinsicSize_mono _ _ h)

theorem eta_le_geometricSize (η : ℝ) (j : ℕ) (s : P.J) :
    ENNReal.ofReal η ≤ P.slab.geometricSize η j s := le_self_add

/-- `W_j` is finite when `D_j` is finite. -/
theorem productSize_lt_top (h : CapSetting P B η L CS CH) {j : ℕ} {s : P.J}
    (hD : P.slab.geometricSize η j s < ⊤) : productSize P B η j s < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hD,
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top
      ((geometricSize_mono η s (Nat.sub_le j 1)).trans_lt hD) (topSize_lt_top h j s)).ne⟩)

end Cap

end Curvature.Recovery.CapProducts
