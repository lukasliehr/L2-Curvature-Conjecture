import Curvature.Angular.Sphere
import Curvature.Measure.Representative
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tangent fields and the separation mask

Definition 80.57 (`st:p1-sphere:forms`). The mask is initially measurable for
the completed product. Its pointwise bounds are only required almost everywhere.
The real and complex fields use the same rank-one operator.
-/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Angular

abbrev Vec (𝕜 : Type*) [RCLike 𝕜] := EuclideanSpace 𝕜 (Fin 3)

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Inclusion of the real coordinate space into the coefficient space. -/
def embed (u : Space) : Vec 𝕜 := WithLp.toLp 2 fun i => RCLike.ofReal (u i)

@[simp] theorem embed_apply (u : Space) (i : Fin 3) :
    embed 𝕜 u i = RCLike.ofReal (u i) := rfl

@[simp] theorem embed_real (u : Space) : embed ℝ u = u := rfl

theorem continuous_embed : Continuous (embed 𝕜) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    RCLike.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))

@[simp] theorem norm_embed (u : Space) : ‖embed 𝕜 u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, embed, Real.norm_eq_abs]

variable {𝕜}

/-- Bilinear dot product without conjugation. -/
def dot (u v : Vec 𝕜) : 𝕜 := ∑ i, u i * v i

theorem inner_eq_sum (u v : Vec 𝕜) :
    ⟪v, u⟫_𝕜 = ∑ i, u i * conj (v i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]

theorem inner_embed (u : Space) (v : Vec 𝕜) :
    ⟪embed 𝕜 u, v⟫_𝕜 = dot (embed 𝕜 u) v := by
  simp [inner_eq_sum, dot, mul_comm]

abbrev Field (𝕜 : Type*) [RCLike 𝕜] := Lp (Vec 𝕜) 2 σ

def Tangent (X : Sphere → Vec 𝕜) : Prop :=
  ∀ᵐ (z : Sphere) ∂σ, ⟪embed 𝕜 z, X z⟫_𝕜 = 0

/-- The subspace of a.e. tangent classes. -/
def tangentFields (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (Field 𝕜) where
  carrier := {X | Tangent (𝕜 := 𝕜) X}
  zero_mem' := by
    change Tangent (𝕜 := 𝕜) (0 : Field 𝕜)
    unfold Tangent
    filter_upwards [Lp.coeFn_zero (E := Vec 𝕜) (p := 2) (μ := σ)] with z hz
    rw [hz]
    simp
  add_mem' := by
    intro X Y hX hY
    change Tangent (𝕜 := 𝕜) (X + Y : Field 𝕜)
    unfold Tangent
    change Tangent X at hX
    change Tangent Y at hY
    unfold Tangent at hX hY
    filter_upwards [Lp.coeFn_add X Y, hX, hY]
      with z hz hx hy
    rw [hz, Pi.add_apply, inner_add_right, hx, hy, add_zero]
  smul_mem' := by
    intro c X hX
    change Tangent (𝕜 := 𝕜) (c • X : Field 𝕜)
    unfold Tangent
    change Tangent X at hX
    unfold Tangent at hX
    filter_upwards [Lp.coeFn_smul c X, hX] with z hz hx
    simp [hz, inner_smul_right, hx]

/-- The manuscript pairs linearly in the first variable. -/
theorem firstLinearPairing (X Y : Field 𝕜) :
    ⟪Y, X⟫_𝕜 = ∫ z, ∑ i, X z i * conj (Y z i) ∂σ := by
  rw [L2.inner_def]
  simp only [inner_eq_sum]

/-- Remove the radial component of a Borel representative at every point. -/
theorem tangent_representative {X : Field 𝕜} (hX : Tangent X) :
    ∃ Z : Sphere → Vec 𝕜, StronglyMeasurable Z ∧ Z =ᵐ[σ] X ∧
      ∀ z : Sphere, ⟪embed 𝕜 z, Z z⟫_𝕜 = 0 := by
  let e : Sphere → Vec 𝕜 := fun z => embed 𝕜 z
  have he : StronglyMeasurable e :=
    ((continuous_embed 𝕜).comp continuous_subtype_val).stronglyMeasurable
  refine ⟨fun z => X z - ⟪e z, X z⟫_𝕜 • e z,
    (Lp.stronglyMeasurable X).sub ((he.inner (𝕜 := 𝕜) (Lp.stronglyMeasurable X)).smul he), ?_, ?_⟩
  · unfold Tangent at hX
    filter_upwards [hX] with z hz
    simp [e, hz]
  · intro z
    simp [e, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]

abbrev pairMeasure := σ.prod σ

def diff (p : Sphere × Sphere) : Space := (p.1 : Space) - (p.2 : Space)

def chord (p : Sphere × Sphere) : ℝ := ‖diff p‖

theorem continuous_diff : Continuous diff := by unfold diff; fun_prop

theorem continuous_chord : Continuous chord := continuous_diff.norm

@[simp] theorem diff_swap (p : Sphere × Sphere) : diff p.swap = -diff p := by
  simp [diff]

@[simp] theorem chord_swap (p : Sphere × Sphere) : chord p.swap = chord p := by
  simp [chord]

/-- Admissibility is invariant under product-a.e. equality. -/
structure Admissible (ρ c C : ℝ) (m : Sphere × Sphere → ℝ) : Prop where
  rho_pos : 0 < ρ
  c_pos : 0 < c
  le : c ≤ C
  measurable : NullMeasurable m pairMeasure
  bounds : ∀ᵐ p ∂pairMeasure, m p ∈ Set.Icc (0 : ℝ) 1
  symm : ∀ᵐ p ∂pairMeasure, m p = m p.swap
  near : ∀ᵐ p ∂pairMeasure, chord p < c * ρ → m p = 0
  far : ∀ᵐ p ∂pairMeasure, C * ρ < chord p → m p = 1

variable {ρ c C : ℝ} {m n : Sphere × Sphere → ℝ}

theorem Admissible.congr (hm : Admissible ρ c C m) (h : m =ᵐ[pairMeasure] n) :
    Admissible ρ c C n := by
  refine ⟨hm.rho_pos, hm.c_pos, hm.le, hm.measurable.congr h, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h, hm.bounds] with p hp hb
    exact hp ▸ hb
  · have hs : MeasurePreserving Prod.swap pairMeasure pairMeasure := Measure.measurePreserving_swap
    filter_upwards [h, hs.quasiMeasurePreserving.ae_eq h, hm.symm] with p hp he hm'
    exact hp.symm.trans (hm'.trans he)
  · filter_upwards [h, hm.near] with p hp hn
    exact hp ▸ hn
  · filter_upwards [h, hm.far] with p hp hf
    exact hp ▸ hf

theorem Admissible.borel (hm : Admissible ρ c C m) :
    ∃ n, Measurable n ∧ m =ᵐ[pairMeasure] n ∧ Admissible ρ c C n := by
  obtain ⟨n, hn, he⟩ := exists_measurable_representative hm.measurable
  exact ⟨n, hn, he, hm.congr he⟩

/-- Orthogonal coordinates realize the matrix `-4mDDᵀ/d⁴`. At zero distance
Lean's real division convention gives the prescribed zero operator. -/
def kernel (𝕜 : Type*) [RCLike 𝕜] (m : Sphere × Sphere → ℝ) (p : Sphere × Sphere) :
    Vec 𝕜 →L[𝕜] Vec 𝕜 :=
  (-4 * m p / chord p ^ 4) • rankOne 𝕜 (embed 𝕜 (diff p)) (embed 𝕜 (diff p))

@[simp] theorem kernel_diag (𝕜 : Type*) [RCLike 𝕜] (m : Sphere × Sphere → ℝ) (z : Sphere) :
    kernel 𝕜 m (z, z) = 0 := by simp [kernel, chord, diff]

def form (K : Sphere × Sphere → Vec 𝕜 →L[𝕜] Vec 𝕜) (X Y : Sphere → Vec 𝕜) : 𝕜 :=
  ∫ p, ⟪K p (Y p.2), X p.1⟫_𝕜 ∂pairMeasure

end Curvature.Angular
