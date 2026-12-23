import Curvature.Recovery.Order.RemainderElliptic

/-!
# Spatial factors for the time derivatives

Lemma `st:fd175-2:spatial-endpoints`. The elliptic recovery adds the missing order of `A₀` to the
spatial norms. All columns follow from the summands of `N_i`, the Sobolev inequality, interpolation
between `L²` and `L⁶`, and the bound in `L^∞` by two consecutive norms in `L⁶`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X)
open Leafwise (size)
open Optical.FixedFace (Dominated)

section Statement

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Arrays

variable (C : Setting I g t) (B : Fin 3 → M → Connection.Mat)

/-- `X = (A,a,dB)` -/
def firstFactors := joined (spatialField C) (joined (accelerationField C) (grad C (matrices B)))
/-- `Y = (A₀,TB)` -/
def secondFactors := joined (temporalField C) (time C (matrices B))
/-- `H = (X,Y)` -/
def factorArray := joined (firstFactors C B) (secondFactors C B)
/-- `Z = (𝐑,TA,dA,dA₀,d²B,dTB)` -/
def derivativeArray := joined (curvatureField C) (joined (time C (spatialField C))
  (joined (grad C (spatialField C)) (joined (grad C (temporalField C))
    (joined (jet C 2 (matrices B)) (grad C (time C (matrices B)))))))

end Arrays

variable {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J) (B : Cartan.Potential I M) (η : ℝ) (m : ℕ)
  {κ : Type*} [Fintype κ]

/-- The columns `L²`, `L⁶` and `L^∞` of the factors `X` and `Y`. -/
structure FactorRow (c : ℝ) (s : K.interval) (V : M → κ → ℝ) : Prop where
  two : ∀ i ≤ m, (h.over K).slice 2 (jet C (i + 1) V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i
  six : ∀ i ≤ m, (h.over K).slice 6 (jet C i V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i
  top : ∀ i < m, (h.over K).slice ⊤ (jet C i V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1)

/-- The columns `L²`, `L³` and `L⁶` of the derivatives `Z`. -/
structure DerivativeRow (c : ℝ) (s : K.interval) (V : M → κ → ℝ) : Prop where
  two : ∀ i ≤ m, (h.over K).slice 2 (jet C i V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m i
  three : ∀ i < m, (h.over K).slice 3 (jet C i V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1)
  six : ∀ i < m, (h.over K).slice 6 (jet C i V) s ≤ ENNReal.ofReal c * h.sizeQ K B η m (i + 1)

/-- The table of Lemma `st:fd175-2:spatial-endpoints` on one leaf with the constant `c`. -/
structure EndpointTable (c : ℝ) (s : K.interval) : Prop where
  factors : FactorRow h K B η m c s (factorArray C B.B)
  first : FactorRow h K B η m c s (firstFactors C B.B)
  second : FactorRow h K B η m c s (secondFactors C B.B)
  three : ∀ i ≤ m, (h.over K).slice 3 (jet C i (firstFactors C B.B)) s ≤
    ENNReal.ofReal c * h.sizeQ K B η m i
  derivatives : DerivativeRow h K B η m c s (derivativeArray C B.B)
  /-- the bound of `d^(r+1)A₀` in `L³` for `r ≤ m` -/
  temporal : ∀ i ≤ m, (h.over K).slice 3 (jet C (i + 1) (temporalField C)) s ≤
    ENNReal.ofReal c * h.sizeQ K B η m i
  /-- the bound of `(A,A₀,dB)` in `L⁴` -/
  low : (h.over K).slice 4 (joined (spatialField C) (joined (temporalField C)
    (grad C (matrices B.B)))) s ≤ ENNReal.ofReal c * ENNReal.ofReal η
  acceleration : (h.over K).slice ⊤ (accelerationField C) s ≤
    ENNReal.ofReal c * ENNReal.ofReal η
  /-- the projections `k` and `q` and the sum `R = k + q` -/
  second_form : FactorRow h K B η m c s (secondField C)
  rotation : FactorRow h K B η m c s (rotationField C)
  bracket : FactorRow h K B η m c s (bracketField C)

end Statement

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

abbrev firstX (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := firstFactors x.C x.B.B
abbrev secondY (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := secondFactors x.C x.B.B
abbrev bothH (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := factorArray x.C x.B.B
abbrev allZ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := derivativeArray x.C x.B.B

theorem smooth_firstX (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.firstX :=
  x.smooth_A.joined (x.smooth_a.joined x.smooth_B'.grad)
theorem smooth_secondY (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.secondY :=
  x.smooth_A₀.joined x.smooth_TB
theorem smooth_bothH (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.bothH :=
  x.smooth_firstX.joined x.smooth_secondY
theorem smooth_allZ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.allZ :=
  x.smooth_R.joined (x.smooth_TA.joined (x.smooth_A.grad.joined (x.smooth_A₀.grad.joined
    ((x.smooth_B'.jet 2).joined x.smooth_TB.grad))))

section Rows

variable {p : ℝ≥0∞} {i : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}

theorem firstX_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.A) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p i x.a) ≲ G)
    (h₃ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.B') ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.firstX) ≲ G :=
  joined_row (fun x => x.smooth_A) (fun x => x.smooth_a.joined x.smooth_B'.grad) hp h₁
    (joined_row (fun x => x.smooth_a) (fun x => x.smooth_B'.grad) hp h₂
      (.le_of (fun x => (x.jets_grad p i x.B').le) h₃))

theorem allZ_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.R) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p i x.TA) ≲ G)
    (h₃ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.A) ≲ G)
    (h₄ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.A₀) ≲ G)
    (h₅ : (fun x : SpatialLeaf Λ m => x.jets p (i + 2) x.B') ≲ G)
    (h₆ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.TB) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.allZ) ≲ G := by
  have hs (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
      SmoothArray x.I (joined (jet x.C 2 x.B') (grad x.C x.TB)) :=
    (x.smooth_B'.jet 2).joined x.smooth_TB.grad
  have hs' (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I
      (joined (grad x.C x.A₀) (joined (jet x.C 2 x.B') (grad x.C x.TB))) :=
    x.smooth_A₀.grad.joined (hs x)
  refine joined_row (fun x => x.smooth_R)
    (fun x => x.smooth_TA.joined (x.smooth_A.grad.joined (hs' x))) hp h₁
    (joined_row (fun x => x.smooth_TA) (fun x => x.smooth_A.grad.joined (hs' x)) hp h₂
      (joined_row (fun x => x.smooth_A.grad) hs' hp ?_
        (joined_row (fun x => x.smooth_A₀.grad) hs hp ?_
          (joined_row (fun x => x.smooth_B'.jet 2) (fun x => x.smooth_TB.grad) hp ?_ ?_))))
  · exact .le_of (fun x => (x.jets_grad p i x.A).le) h₃
  · exact .le_of (fun x => (x.jets_grad p i x.A₀).le) h₄
  · exact .le_of (fun x => (x.jets_jet p 2 x.B' i).le) h₅
  · exact .le_of (fun x => (x.jets_grad p i x.TB).le) h₆

/-- The inhomogeneous part of (S) for the jets. -/
theorem bounded_row {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) (hG : ∀ x, G x < ⊤)
    (h₀ : (fun x : SpatialLeaf Λ m => x.jets 6 i (U x)) ≲ G)
    (h₁ : (fun x : SpatialLeaf Λ m => x.jets 6 (i + 1) (U x)) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets ⊤ i (U x)) ≲ G := by
  refine .le_of (fun x => ?_) (((h₁.add h₀).scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin i → Fin 3) × κ)))
  have he := x.grad_jets 6 i (U x)
  exact (level_bounded x.C x.level ((hU x).jet i) x.inputs.sobolev (h₀.lt_top (hG x))
    (he.trans_lt (h₁.lt_top (hG x)))).trans_eq (congrArg (fun a =>
      (Fintype.card ((Fin i → Fin 3) × κ) : ℝ≥0∞) * (ENNReal.ofReal Λ.scalar *
        (a + x.jets 6 i (U x)))) he)

variable (hm : 1 ≤ m)
include hm

theorem acceleration_two (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.a) ≲ fun x => x.Q i :=
  (a_row 2 (i + 1)).trans (temporal_two hm hi)

theorem firstX_two (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.firstX) ≲ fun x => x.Q i :=
  firstX_row (by norm_num) (A_two hi) (acceleration_two hm hi) (B_two hi)

omit hm in
theorem firstX_three (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.firstX) ≲ fun x => x.Q i :=
  firstX_row (by norm_num) (A_three hi) (acceleration_three hi) (B_three hi)

theorem firstX_six (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.firstX) ≲ fun x => x.Q i :=
  firstX_row (by norm_num) (A_six hi) ((a_row 6 i).trans (temporal_six hm hi)) (B_six hi)

theorem secondY_two (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.secondY) ≲ fun x => x.Q i :=
  joined_row (fun x => x.smooth_A₀) (fun x => x.smooth_TB) (by norm_num) (temporal_two hm hi)
    (TB_two hi)

theorem secondY_six (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.secondY) ≲ fun x => x.Q i :=
  joined_row (fun x => x.smooth_A₀) (fun x => x.smooth_TB) (by norm_num) (temporal_six hm hi)
    (TB_six hi)

/-- `d^(r+1)A₀` in `L³` for all `r ≤ m`. -/
theorem temporal_three (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 (i + 1) x.A₀) ≲ fun x => x.Q i := by
  rcases hi.lt_or_eq with hi | rfl
  · exact A₀_three hi
  · exact .le_of (fun x => joined_right 3 _ x x.E₀ x.A₀) ((pair_three hm).trans total_top)

theorem allZ_two (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 i x.allZ) ≲ fun x => x.Q i :=
  allZ_row (by norm_num) (R_two hi) (TA_two hi) (A_two hi) (temporal_two hm hi) (B_two hi)
    (TB_two hi)

theorem allZ_three (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.allZ) ≲ fun x => x.Q (i + 1) :=
  allZ_row (by norm_num) (R_three hi) (TA_three hi) (A_three hi)
    ((temporal_three hm hi.le).trans (Q_row (Nat.le_succ i))) (B_three hi)
    (TB_three (Nat.succ_pos i) hi)

theorem allZ_six (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.allZ) ≲ fun x => x.Q (i + 1) :=
  allZ_row (by norm_num) (R_six hi) (TA_six hi) (A_six hi) (temporal_six hm hi) (B_six hi)
    (TB_six hi)

theorem bothH_two (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.bothH) ≲ fun x => x.Q i :=
  joined_row (fun x => x.smooth_firstX) (fun x => x.smooth_secondY) (by norm_num)
    (firstX_two hm hi) (secondY_two hm hi)

theorem bothH_six (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.bothH) ≲ fun x => x.Q i :=
  joined_row (fun x => x.smooth_firstX) (fun x => x.smooth_secondY) (by norm_num)
    (firstX_six hm hi) (secondY_six hm hi)

/-- The infinity slots, from two consecutive bounds in `L⁶`. -/
theorem bothH_top (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets ⊤ i x.bothH) ≲ fun x => x.Q (i + 1) :=
  bounded_row (fun x => x.smooth_bothH) (fun x => x.Q_lt_top _)
    ((bothH_six hm hi.le).trans (Q_row (Nat.le_succ i))) (bothH_six hm hi)

end Rows

/-! ### The low bound in `L⁴` -/

theorem A_four : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.norm 4 x.A) ≲
    fun x => ENNReal.ofReal x.η := .le_of (fun x => x.norm_mono 4 fun q => by
  refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (connection_low (by simp))

theorem dB_four : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 4 1 x.B') ≲
    fun x => ENNReal.ofReal x.η := by
  have h := Leafwise.size_between (μ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure)
    (p := 2) (q := 6) (r := 4) (F := fun x => ENNReal.ofReal x.η) (θ := 3/4)
    (jetLength_regular (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_B') 1)
    ⟨by norm_num,by norm_num⟩ ?_ (jets_size (dB_low (by simp))) (jets_size (dB_low (by simp)))
  · rwa [size_jetLength] at h
  · rw [show (1:ℝ) - 3/4 = 1/4 by norm_num,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

theorem low_four : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.norm 4 (joined x.A (joined x.A₀ (grad x.C x.B')))) ≲ fun x => ENNReal.ofReal x.η := by
  refine .le_of (fun x => (x.jets_zero 4 _).ge) (joined_row (fun x => x.smooth_A)
    (fun x => x.smooth_A₀.joined x.smooth_B'.grad) (by norm_num) ?_
      (joined_row (fun x => x.smooth_A₀) (fun x => x.smooth_B'.grad) (by norm_num) ?_ ?_))
  · exact .le_of (fun x => (x.jets_zero 4 x.A).le) A_four
  · exact .le_of (fun x => (x.jets_zero 4 x.A₀).le) (A₀_low (by simp))
  · exact .le_of (fun x => (x.jets_grad 4 0 x.B').le) dB_four

/-! ### Fixed linear images -/

/-- The bracket coefficient `R = k + q` as a linear image of `H`. -/
def bracketMap : (((Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 ⊕ Fin 3 × Fin 3 × Fin 4 × Fin 4)) ⊕
    ((Unit × Fin 4 × Fin 4) ⊕ Fin 3 × Fin 4 × Fin 4) → ℝ) →ₗ[ℝ] Fin 3 × Fin 3 → ℝ :=
  secondMap ∘ₗ LinearMap.funLeft ℝ ℝ (fun b => .inl (.inl b)) +
    LinearMap.funLeft ℝ ℝ Prod.swap ∘ₗ rotationMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (fun b => .inr (.inl b))

theorem bracket_projection (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
    bracketField x.C = fun p => bracketMap (x.bothH p) := by
  funext p a
  exact congrArg (· + x.C.q p a.2 a.1) (congrFun (congrFun (second_projection x.C) p) a)

theorem factor_eventually (hm : 1 ≤ m) (Φ : (_ → ℝ) →ₗ[ℝ] κ → ℝ) : ∀ᶠ c : ℝ in atTop,
    ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      FactorRow x.h x.K x.B x.η m c x.s fun p => Φ (x.bothH p) := by
  have hΦ (p : ℝ≥0∞) (i : ℕ) := linear_row (U := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.bothH)
    (fun x => x.smooth_bothH) Φ p i
  have h := (Set.finite_Iic m).eventually_all.mpr fun i hi =>
    (eventually_bound ((hΦ 2 (i + 1)).trans (bothH_two hm hi))).and
      (eventually_bound ((hΦ 6 i).trans (bothH_six hm hi)))
  have h' := (Set.finite_Iio m).eventually_all.mpr fun i hi =>
    eventually_bound ((hΦ ⊤ i).trans (bothH_top hm hi))
  filter_upwards [h,h'] with c hc hc' x
  exact ⟨fun i hi => (hc i hi).1 x,fun i hi => (hc i hi).2 x,fun i hi => hc' i hi x⟩

theorem cubic_eventually (Φ : (_ → ℝ) →ₗ[ℝ] κ → ℝ) : ∀ᶠ c : ℝ in atTop,
    ∀ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m), ∀ i ≤ m,
      (x.h.over x.K).slice 3 (jet x.C i fun p => Φ (x.firstX p)) x.s ≤
        ENNReal.ofReal c * x.h.sizeQ x.K x.B x.η m i := by
  have h := (Set.finite_Iic m).eventually_all.mpr fun i hi => eventually_bound
    ((linear_row (U := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.firstX)
      (fun x => x.smooth_firstX) Φ 3 i).trans (firstX_three hi))
  filter_upwards [h] with c hc x i hi
  exact hc i hi x

theorem derivative_eventually (hm : 1 ≤ m) (Φ : (_ → ℝ) →ₗ[ℝ] κ → ℝ) : ∀ᶠ c : ℝ in atTop,
    ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      DerivativeRow x.h x.K x.B x.η m c x.s fun p => Φ (x.allZ p) := by
  have hΦ (p : ℝ≥0∞) (i : ℕ) := linear_row (U := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.allZ)
    (fun x => x.smooth_allZ) Φ p i
  have h := (Set.finite_Iic m).eventually_all.mpr fun i hi =>
    eventually_bound ((hΦ 2 i).trans (allZ_two hm hi))
  have h' := (Set.finite_Iio m).eventually_all.mpr fun i hi =>
    (eventually_bound ((hΦ 3 i).trans (allZ_three hm hi))).and
      (eventually_bound ((hΦ 6 i).trans (allZ_six hm hi)))
  filter_upwards [h,h'] with c hc hc' x
  exact ⟨fun i hi => hc i hi x,fun i hi => (hc' i hi).1 x,fun i hi => (hc' i hi).2 x⟩

end SpatialLeaf

open SpatialLeaf in
theorem endpoints_eventually {Λ : SpatialConstants} {m : ℕ} (hm : 1 ≤ m) : ∀ᶠ c : ℝ in atTop,
    ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, EndpointTable x.h x.K x.B x.η m c x.s := by
  have h₃ : ∀ᶠ c : ℝ in atTop, ∀ i ∈ Iic m, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
      x.jets 3 (i + 1) x.A₀ ≤ ENNReal.ofReal c * x.Q i :=
    (Set.finite_Iic m).eventually_all.mpr fun i hi => eventually_bound (temporal_three hm hi)
  filter_upwards [factor_eventually hm LinearMap.id,factor_eventually hm (.funLeft ℝ ℝ Sum.inl),
    factor_eventually hm (.funLeft ℝ ℝ Sum.inr),cubic_eventually LinearMap.id,
    derivative_eventually hm LinearMap.id,h₃,eventually_bound low_four,eventually_bound a_top,
    factor_eventually hm (secondMap ∘ₗ .funLeft ℝ ℝ fun b => .inl (.inl b)),
    factor_eventually hm (rotationMap ∘ₗ .funLeft ℝ ℝ fun b => .inr (.inl b)),
    factor_eventually hm bracketMap] with c hH hX hY hX₃ hZ h₃ h₄ ha hk hq hR x
  exact {
    factors := hH x
    first := hX x
    second := hY x
    three := hX₃ x
    derivatives := hZ x
    temporal := fun i hi => h₃ i hi x
    low := h₄ x
    acceleration := ha x
    second_form := by
      have h := hk x
      rwa [show (fun p => (secondMap ∘ₗ LinearMap.funLeft ℝ ℝ fun b => .inl (.inl b))
        (x.bothH p)) = secondField x.C from (second_projection x.C).symm] at h
    rotation := by
      have h := hq x
      rwa [show (fun p => (rotationMap ∘ₗ LinearMap.funLeft ℝ ℝ fun b => .inr (.inl b))
        (x.bothH p)) = rotationField x.C from (rotation_projection x.C).symm] at h
    bracket := by
      rw [bracket_projection x]
      exact hR x }

/-- **Lemma** `st:fd175-2:spatial-endpoints`. The table of the factors `X = (A,a,dB)`,
`Y = (A₀,TB)`, `H = (X,Y)` and of the derivatives `Z = (𝐑,TA,dA,dA₀,d²B,dTB)` holds on every leaf
with one constant for all data with the fixed parameters. The last three rows are the projections
`k`, `q` and the sum `R = k + q`. -/
theorem spatial_endpoints (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      EndpointTable D.h D.K D.B D.η m c s := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc⟩ := ((eventually_ge_atTop 1).and
      (endpoints_eventually.{u₁,u₂,u₃,u₄} (Λ := Λ) hm)).exists
    exact ⟨c,h₁,fun D s => hc ⟨D,s⟩⟩
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

open SpatialLeaf in
/-- The same table for every fixed linear image of the entries of `H`, `X` and `Z`. -/
theorem endpoint_projections (Λ : SpatialConstants) (m : ℕ) {κ : Type*} [Fintype κ]
    (Φ : (_ → ℝ) →ₗ[ℝ] κ → ℝ) (Φ' : (_ → ℝ) →ₗ[ℝ] κ → ℝ) (Φ'' : (_ → ℝ) →ₗ[ℝ] κ → ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      FactorRow D.h D.K D.B D.η m c s (fun p => Φ (factorArray D.C D.B.B p)) ∧
      (∀ i ≤ m, (D.h.over D.K).slice 3 (jet D.C i fun p => Φ' (firstFactors D.C D.B.B p)) s ≤
        ENNReal.ofReal c * D.h.sizeQ D.K D.B D.η m i) ∧
      DerivativeRow D.h D.K D.B D.η m c s (fun p => Φ'' (derivativeArray D.C D.B.B p)) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc₁,hc₂,hc₃⟩ := ((eventually_ge_atTop 1).and
      ((factor_eventually.{u₁,u₂,u₃,u₄} (Λ := Λ) hm Φ).and
        ((cubic_eventually.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) Φ').and
          (derivative_eventually.{u₁,u₂,u₃,u₄} (Λ := Λ) hm Φ'')))).exists
    exact ⟨c,h₁,fun D s => ⟨hc₁ ⟨D,s⟩,hc₂ ⟨D,s⟩,hc₃ ⟨D,s⟩⟩⟩
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
