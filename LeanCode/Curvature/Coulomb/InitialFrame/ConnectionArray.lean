import Curvature.Coulomb.InitialFrame.Products
import Curvature.Elliptic.ReferenceChart.Entries

/-!
# Initial Coulomb frame estimates

Lemma `st:fd038-2:initial-frame`. Let `f₀` be the canonical frame of a coordinate datum of size
`η ≤ η₀` and `Γ_*` its classical coordinate rotational connection. The matrices `A_l` have the
lowered rotational entries `(Γ_*(f_{0,l}))_{ij}` and the time-row entries `k(f_{0,l},f_{0,j})`, the
other entries are determined by skew-symmetry. Then `div(qΓ_*) = 0` in distributions, and
`‖Γ_*‖_{H¹} + ‖A‖_{H¹} + sup_{2≤p≤6} (‖Df₀‖_p + ‖Γ_*‖_p + ‖A‖_p) ≤ C_f η` with an absolute `C_f`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Canonical (lowCost lowCost_pos)
open Elliptic.ReferenceChart (Pair Entries)

local notation "I" => 𝓘(ℝ, X)

/-! ### The matrices `A_l` -/

/-- The lowered matrix with rotational block `Γ` and time row `κ`, determined by
skew-symmetry. -/
def lowerMatrix (Γ : Mat₃) (κ : Fin 3 → ℝ) : Connection.Mat :=
  Matrix.of (Fin.cons (Fin.cons 0 κ) fun i => Fin.cons (-κ i) (Γ i))

/-- The matrix `A_l` in lowered entries: `(A_l)_{ij} = (Γ_*(f_{0,l}))_{ij}` and
`(A_l)_{0j} = k(f_{0,l},f_{0,j})`. -/
def connectionMatrix {g : BilinearField I X} (hg : IsRiemannian I g) (k : Field X ℝ 2) (l : Fin 3)
    (x : X) : Connection.Mat :=
  lowerMatrix (rotational hg.toSmoothMetric (initialFrame g) x fun _ => initialFrame g l x)
    fun j => k x ![initialFrame g l x, initialFrame g j x]

/-- The independent lowered entries of `A = (A₁,A₂,A₃)`. -/
def connectionArray {g : BilinearField I X} (hg : IsRiemannian I g) (k : Field X ℝ 2) (x : X) :
    Entries (Fin 3) :=
  WithLp.toLp 2 fun q => connectionMatrix hg k q.1 x q.2.val.1 q.2.val.2

variable {g : BilinearField I X} {k : Field X ℝ 2}

theorem connectionMatrix_rotation (hg : IsRiemannian I g) (l i j : Fin 3) (x : X) :
    connectionMatrix hg k l x i.succ j.succ =
      rotational hg.toSmoothMetric (initialFrame g) x (fun _ => initialFrame g l x) i j := rfl

theorem connectionMatrix_time (hg : IsRiemannian I g) (l j : Fin 3) (x : X) :
    connectionMatrix hg k l x 0 j.succ = k x ![initialFrame g l x, initialFrame g j x] := rfl

/-- The matrices `A_l` are skew in lowered entries. -/
theorem SmallDatum.connectionMatrix_skew (h : SmallDatum g k) (l : Fin 3) (x : X) :
    (connectionMatrix h.riemannian k l x).transpose = -connectionMatrix h.riemannian k l x := by
  have hs := mem_skew₃.mp (rotational_skew h.riemannian h.frame x fun _ => initialFrame g l x)
  ext α β
  change connectionMatrix h.riemannian k l x β α = -connectionMatrix h.riemannian k l x α β
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · exact neg_zero.symm
  · rfl
  · exact (neg_neg _).symm
  · exact hs i j

/-! ### Expansions in the coordinates -/

theorem form_expansion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Field X V 1) (x v : X) : U x (fun _ => v) = ∑ b, v b • components U x b := by
  have h₁ := update_axes (U x) (fun _ => v) 0 v
  have h₂ (w : X) : (update (fun _ => v) 0 w : Fin 1 → X) = fun _ => w := by
    funext j
    rw [Fin.fin_one_eq_zero j, update_self]
  rw [h₂] at h₁
  refine h₁.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [h₂, components_value]
  rfl

theorem tensor_expansion (k : Field X ℝ 2) (x v w : X) :
    k x ![v, w] = ∑ a, ∑ b, v a * (w b * components₂ k x a b) := by
  have h₁ := update_axes (k x) ![v, w] 0 v
  have h₂ (u : X) : (update ![v, w] 0 u : Fin 2 → X) = ![u, w] := by
    funext j
    fin_cases j <;> rfl
  have h₃ (u u' : X) : (update ![u, w] 1 u' : Fin 2 → X) = ![u, u'] := by
    funext j
    fin_cases j <;> rfl
  rw [h₂] at h₁
  refine h₁.trans (Finset.sum_congr rfl fun a _ => ?_)
  have h₄ := update_axes (k x) ![axis a, w] 1 w
  rw [h₃] at h₄
  rw [h₂, h₄, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h₃]
  rfl

/-! ### Entries -/

/-- The entry of a matrix as a linear function. -/
def entryMap (i j : Fin 3) : Mat₃ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

theorem entryMap_apply (i j : Fin 3) (M : Mat₃) : entryMap i j M = M i j := rfl

theorem entryMap_le (i j : Fin 3) (M : Mat₃) : ‖entryMap i j M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq M, frobenius_inner, entryMap_apply, Real.norm_eq_abs, sq_abs, sq]
  have h₁ := Finset.single_le_sum (f := fun i => ∑ j, M i j * M i j)
    (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)) (Finset.mem_univ i)
  exact (Finset.single_le_sum (f := fun j => M i j * M i j)
    (fun j _ => mul_self_nonneg (M i j)) (Finset.mem_univ j)).trans h₁

namespace SmallDatum

variable (h : SmallDatum g k) {C : ℝ}
include h

theorem eta_le_one : eta g k ≤ 1 :=
  h.eta_le_half.trans (by rw [one_div]; exact ENNReal.inv_le_one.mpr one_le_two)

/-- The entries of the second fundamental form. -/
theorem second_entry (i j : Fin 3) : Controlled (eta g k) lowCost fun x => components₂ k x i j := by
  have hk := components₂_smooth h.datum.smooth
  have h₁ : normOne (components₂ k) ≤ eta g k := le_add_self
  rw [normOne, Canonical.order_one] at h₁
  exact (controlled_of_two hk h.datum.eta_lt_top (le_self_add.trans h₁)
    (le_add_self.trans h₁)).linear (entryMap i j) (entryMap_le i j)

/-- All lowered entries of the matrices `A_l`. -/
theorem entry_controlled (hC : 0 ≤ C)
    (hF : Factor (eta g k) C fun x => frameArray fun j => initialFrame g j x)
    (hΓ : Controlled (eta g k) C (components
      (rotational h.riemannian.toSmoothMetric (initialFrame g)))) (l : Fin 3) (α β : Fin 4) :
    Controlled (eta g k) (18 * (C * C) + 324 * (C * (C * lowCost)))
      fun x => connectionMatrix h.riemannian k l x α β := by
  have hη := h.eta_le_one
  have hl := lowCost_pos.le
  have h₀ : 0 ≤ 18 * (C * C) := by positivity
  have h₀' : 0 ≤ 324 * (C * (C * lowCost)) := by positivity
  have f₁ (b j : Fin 3) : Factor (eta g k) C fun x => initialFrame g j x b :=
    hF.linear (entryMap b j) (entryMap_le b j)
  have hκ (j : Fin 3) : Controlled (eta g k) (324 * (C * (C * lowCost)))
      fun x => k x ![initialFrame g l x, initialFrame g j x] := by
    have h₁ (a b : Fin 3) : Controlled (eta g k) (6 * (C * (6 * (C * lowCost)))) fun x =>
        initialFrame g l x a * (initialFrame g j x b * components₂ k x a b) :=
      (f₁ a l).mul ((f₁ b j).mul (h.second_entry a b) hC hl hη) hC (by positivity) hη
    have h₂ := Controlled.sum Finset.univ (by positivity) fun a _ =>
      Controlled.sum Finset.univ (by positivity) fun b _ => h₁ a b
    refine (h₂.mono (le_of_eq ?_)).congr fun x => tensor_expansion k x _ _
    rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hr (i j : Fin 3) : Controlled (eta g k) (18 * (C * C)) fun x =>
      rotational h.riemannian.toSmoothMetric (initialFrame g) x
        (fun _ => initialFrame g l x) i j := by
    have h₁ (b : Fin 3) : Controlled (eta g k) C fun x => components
        (rotational h.riemannian.toSmoothMetric (initialFrame g)) x b i j :=
      (hΓ.linear (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Mat₃) b)
        fun v => PiLp.norm_apply_le v b).linear (entryMap i j) (entryMap_le i j)
    have h₂ := Controlled.sum Finset.univ (by positivity) fun b _ =>
      (f₁ b l).mul (h₁ b) hC hC hη
    refine (h₂.mono (le_of_eq ?_)).congr fun x => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    · rw [form_expansion, Matrix.sum_apply]
      rfl
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · exact (controlled_zero (c := 0)).mono (by positivity)
  · exact (hκ j).mono (le_add_of_nonneg_left h₀)
  · refine Controlled.mono ?_ (le_add_of_nonneg_left h₀)
    exact (hκ i).linear (-ContinuousLinearMap.id ℝ ℝ) fun v => (norm_neg v).le
  · exact (hr i j).mono (le_add_of_nonneg_right h₀')

end SmallDatum

/-! ### The lemma -/

/-- Lemma `st:fd038-2:initial-frame`. The constant is chosen before the datum. The last estimate has
the norms of `H¹(dx)` as sums over the multi-indices instead of the ordered derivative arrays. -/
theorem initial_frame_estimates : ∃ C_f : ℝ, 0 < C_f ∧
    ∀ (g : BilinearField I X) (k : Field X ℝ 2) (h : SmallDatum g k),
    let Γ := rotational h.riemannian.toSmoothMetric (initialFrame g)
    let A := connectionArray h.riemannian k
    let S := ⨆ p ∈ Icc (2:ℝ≥0∞) 6,
      (eLpNorm (classicalGradient fun x => frameArray fun j => initialFrame g j x) p volume +
        eLpNorm (components Γ) p volume + eLpNorm A p volume)
    (ContDiff ℝ ∞ (components Γ) ∧ ContDiff ℝ ∞ A) ∧
    (∀ χ : Elliptic.Test ⊤, ∑ i, ∑ j, (∫ y, fderiv ℝ χ y (axis i) •
      (flux g y i j • components Γ y j) : Mat₃) = 0) ∧
    normOne (components Γ) + normOne A + S ≤ ENNReal.ofReal C_f * eta g k ∧
    indexNorm (components Γ) + indexNorm A + S ≤ ENNReal.ofReal C_f * eta g k := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_bounds
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hl := lowCost_pos.le
  let D : ℝ := Fintype.card (Fin 3 × Pair) * (18 * (C * C) + 324 * (C * (C * lowCost)))
  have hD : 0 ≤ D := by positivity
  refine ⟨6 * C + 5 * D, by positivity, fun g k h => ?_⟩
  intro Γ A S
  obtain ⟨h₁, h₂, h₃, -⟩ := hb g k h
  have hF : Factor (eta g k) C fun x => frameArray fun j => initialFrame g j x :=
    ⟨h.array_smooth, h₁, (h₂ 3 ⟨by norm_num, by norm_num⟩).1⟩
  have hΓ : Controlled (eta g k) C (components Γ) :=
    ⟨components_smooth h.connection_smooth, fun p hp => (h₂ p hp).2, h₃⟩
  have hA : Controlled (eta g k) D A := controlled_array (by positivity) fun q =>
    h.entry_controlled hC₀ hF hΓ q.1 q.2.val.1 q.2.val.2
  have hS : S ≤ ENNReal.ofReal (2 * C + D) * eta g k := by
    refine iSup₂_le fun p hp => ?_
    refine (add_le_add (add_le_add (h₂ p hp).1 (h₂ p hp).2) (hA.values p hp)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) hD, two_mul, ENNReal.ofReal_add hC₀ hC₀, add_mul,
      add_mul]
  have hs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s t : ℝ≥0∞}
      (h₄ : s ≤ ENNReal.ofReal a * eta g k) (h₅ : t ≤ ENNReal.ofReal b * eta g k)
      (hle : a + b + (2 * C + D) ≤ 6 * C + 5 * D) :
      s + t + S ≤ ENNReal.ofReal (6 * C + 5 * D) * eta g k := by
    refine (add_le_add (add_le_add h₄ h₅) hS).trans ?_
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add ha hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
  refine ⟨⟨hΓ.smooth, hA.smooth⟩, fun χ => ?_, ?_, ?_⟩
  · have h₄ := h.coordinate_test χ
    simpa only [components_value] using h₄
  · exact hs (by positivity) (by positivity) (hΓ.normOne_le hC₀) (hA.normOne_le hD) (by linarith)
  · exact hs (by positivity) (by positivity) hΓ.indexNorm_le hA.indexNorm_le (by linarith)

end Curvature.Coulomb.InitialFrame
