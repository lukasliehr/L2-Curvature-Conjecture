import Curvature.Initial.RowHolder
import Curvature.ProductSlab.Atoms.Weak
import Curvature.ProductSlab.Impulse.StripLinear
import Curvature.Strategy.Bootstrap.Arrays

/-!
# The null form of two scalars with weak derivatives

Definition `st:improve2B:null-form`. For scalars a, c in `L¹_loc` with weak frame derivatives in
`L²_loc` the null form `Q_ij(a,c) = e_ia e_jc - e_ja e_ic` is in `L¹_loc` by Hölder, and its class
does not depend on the representatives of the derivatives. The local norms are taken on the compact
cylinders of the closed slab. The arrays of (B9) and (B10) are the null forms and the contracted
products of the entries of the spatial connection, with independent pairs of internal labels.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (along)
open Restart.Completed (ofFunction ofFunction_apply)
open Wave (Point)
open Wave.Normal

section Pointwise

variable {M 𝕜 : Type*} [RCLike 𝕜] {x y x' y' : Fin 3 → M → 𝕜} (i j : Fin 3)

/-- The null form `Q_ij = x_iy_j - x_jy_i` of two gradient fields `x_i = e_ia` and `y_i = e_ic`. -/
def nullForm (x y : Fin 3 → M → 𝕜) (i j : Fin 3) (p : M) : 𝕜 := x i p * y j p - x j p * y i p

theorem nullForm_ofReal (x y : Fin 3 → M → ℝ) (p : M) : ((nullForm x y i j p : ℝ) : 𝕜) =
    nullForm (fun k p => (x k p : 𝕜)) (fun k p => (y k p : 𝕜)) i j p := by
  simp only [nullForm,RCLike.ofReal_sub,RCLike.ofReal_mul]

theorem nullForm_swap (p : M) : nullForm x y j i p = -nullForm x y i j p := by
  rw [nullForm,nullForm,neg_sub]

variable [MeasurableSpace M] {μ : Measure M}

theorem nullForm_congr (hx : ∀ k, x k =ᵐ[μ] x' k) (hy : ∀ k, y k =ᵐ[μ] y' k) :
    nullForm x y i j =ᵐ[μ] nullForm x' y' i j := by
  filter_upwards [hx i,hx j,hy i,hy j] with p h₁ h₂ h₃ h₄
  rw [nullForm,nullForm,h₁,h₂,h₃,h₄]

/-- The bound of the null form in `L¹` by the norms of the derivatives in `L²`. -/
theorem nullForm_bound (hx : ∀ k, MemLp (x k) 2 μ) (hy : ∀ k, MemLp (y k) 2 μ) :
    MemLp (nullForm x y i j) 1 μ ∧ eLpNorm (nullForm x y i j) 1 μ ≤
      eLpNorm (x i) 2 μ * eLpNorm (y j) 2 μ + eLpNorm (x j) 2 μ * eLpNorm (y i) 2 μ := by
  have h (k l : Fin 3) := Initial.RowHolder.holder (r := 1)
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) (hx k) (hy l) ((hx k).1.mul (hy l).1)
    (.of_forall fun p => (norm_mul (x k p) (y l p)).le)
  exact ⟨(h i j).1.sub (h j i).1,
    (eLpNorm_sub_le (h i j).1.1 (h j i).1.1 le_rfl).trans (add_le_add (h i j).2.1 (h j i).2.1)⟩

end Pointwise

namespace Product

variable {S : ℝ} (P : Product S)

/-- The scalar a is in `L¹_loc` and has the weak derivatives `x_i = e_ia` in `L²_loc`. The norms are
taken for the slab measure on compact cylinders. -/
structure WeakGradient (a : Point 3 → ℂ) (x : Fin 3 → Point 3 → ℂ) : Prop where
  source : ∀ L, MemLp a 1 (P.volumeOn (Impulse.cylinder S L))
  square : ∀ i L, MemLp (x i) 2 (P.volumeOn (Impulse.cylinder S L))
  weak : ∀ i, along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) a) =
    ofFunction volume (openStrip 0 S) (x i)

variable {P} {a c : Point 3 → ℂ} {x y x' y' : Fin 3 → Point 3 → ℂ}

/-- The weak derivatives of a scalar are unique. -/
theorem WeakGradient.unique (h : P.WeakGradient a x) (h' : P.WeakGradient a x') (i : Fin 3) :
    x i =ᵐ[P.vol] x' i := by
  have h₁ := P.locally_integrable (h.square i)
  have h₂ := P.locally_integrable (h'.square i)
  have hz : (x i - x' i) =ᵐ[volume.restrict (openStrip 0 S)] 0 := by
    refine Sobolev.test_separation (h₁.sub h₂) fun φ => ?_
    have he := congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => T φ) ((h.weak i).symm.trans (h'.weak i))
    change ofFunction volume (openStrip 0 S) (x i) φ = ofFunction volume (openStrip 0 S) (x' i) φ
      at he
    rw [ofFunction_apply h₁,ofFunction_apply h₂] at he
    rw [Sobolev.test_integral_eq]
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (Sobolev.integrable_test_smul h₁ φ) (Sobolev.integrable_test_smul h₂ φ),he,
      sub_self]
  rw [Impulse.open_strip_measure,slab_measure] at hz
  filter_upwards [(P.volumeOn_ac _).ae_le hz] with p hp
  exact sub_eq_zero.mp hp

/-- The weak derivatives do not depend on the representative of the scalar. -/
theorem WeakGradient.congr (h : P.WeakGradient a x) (ha : a =ᵐ[P.vol] c)
    (hx : ∀ i, x i =ᵐ[P.vol] x' i) : P.WeakGradient c x' := by
  have hl {v w : Point 3 → ℂ} (he : v =ᵐ[P.vol] w) (L : ℝ) :
      v =ᵐ[P.volumeOn (Impulse.cylinder S L)] w :=
    (Measure.absolutelyContinuous_of_le (P.volumeOn_mono (cylinder_strip L))).ae_le he
  have ho {v w : Point 3 → ℂ} (he : v =ᵐ[P.vol] w) : v =ᵐ[volume.restrict (openStrip 0 S)] w :=
    ae_mono (Measure.restrict_mono openStrip_subset le_rfl) ((P.ac_volumeOn Subset.rfl).ae_le he)
  refine ⟨fun L => (h.source L).ae_eq (hl ha L),fun i L => (h.square i L).ae_eq (hl (hx i) L),
    fun i => ?_⟩
  rw [← Impulse.ofFunction_ae (ho ha) (P.locally_coordinates fun L =>
      memLp_one_iff_integrable.mp (h.source L)),
    ← Impulse.ofFunction_ae (ho (hx i)) (P.locally_integrable (h.square i)),h.weak i]

/-- For smooth scalars the weak derivatives are the classical ones. -/
theorem WeakGradient.of_smooth (ha : ContDiffOn ℝ ∞ a (strip 0 S)) :
    P.WeakGradient a fun i => P.d i a where
  source := P.local_continuous ha.continuousOn 1
  square i := P.local_continuous (P.d_smooth ha i).continuousOn 2
  weak := P.along_smooth ha

/-- Smooth real scalars as complex scalars. -/
theorem WeakGradient.of_real {v : Point 3 → ℝ} (hv : ContDiffOn ℝ ∞ v (strip 0 S)) :
    P.WeakGradient (fun p => (v p : ℂ)) fun i p => ((P.d i v p : ℝ) : ℂ) := by
  have hc : ContDiffOn ℝ ∞ (fun p => (v p : ℂ)) (strip 0 S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hv
  refine (WeakGradient.of_smooth (P := P) hc).congr EventuallyEq.rfl fun i => ?_
  exact (P.volumeOn_ac _).ae_le (ae_restrict_of_forall_mem (strip_measurable S)
    fun p hp => P.d_clm hv hp i Complex.ofRealCLM)

/-- Definition `st:improve2B:null-form`. The null form is in `L¹_loc` on the closed slab, with the
bound by the norms of the derivatives in `L²`, and its class does not depend on the
representatives. -/
theorem null_form (h : P.WeakGradient a x) (k : P.WeakGradient c y) (i j : Fin 3) :
    (∀ L, MemLp (nullForm x y i j) 1 (P.volumeOn (Impulse.cylinder S L)) ∧
      eLpNorm (nullForm x y i j) 1 (P.volumeOn (Impulse.cylinder S L)) ≤
        eLpNorm (x i) 2 (P.volumeOn (Impulse.cylinder S L)) *
          eLpNorm (y j) 2 (P.volumeOn (Impulse.cylinder S L)) +
        eLpNorm (x j) 2 (P.volumeOn (Impulse.cylinder S L)) *
          eLpNorm (y i) 2 (P.volumeOn (Impulse.cylinder S L))) ∧
    ∀ x' y', P.WeakGradient a x' → P.WeakGradient c y' →
      nullForm x y i j =ᵐ[P.vol] nullForm x' y' i j :=
  ⟨fun L => nullForm_bound i j (fun l => h.square l L) fun l => k.square l L,
    fun _ _ h' k' => nullForm_congr i j (h.unique h') (k.unique k')⟩

variable (P)

/-- The array of (B9), `Q_ij((A_l)_{αβ},(A_k)_{γδ})` with independent labels in the two factors. -/
def nullArray (A : Point 3 → Entries) :
    (Fin 3 × Fin 3) × (Fin 3 × Slot) × (Fin 3 × Slot) → Point 3 → ℝ := fun a =>
  nullForm (fun i => P.d i fun p => A p a.2.1) (fun i => P.d i fun p => A p a.2.2) a.1.1 a.1.2

/-- The array of (B10), `∑ₗ e_m((A_l)_{αβ}) e_l((A_k)_{γδ})` with the free labels m, k. -/
def crossArray (A : Point 3 → Entries) : (Fin 3 × Fin 3) × Slot × Slot → Point 3 → ℝ :=
  fun a p => ∑ l : Fin 3,
    P.d a.1.1 (fun q => A q (l,a.2.1)) p * P.d l (fun q => A q (a.1.2,a.2.2)) p

theorem card_arrays :
    Fintype.card ((Fin 3 × Fin 3) × (Fin 3 × Slot) × (Fin 3 × Slot)) = 36 * 3 ^ 4 ∧
      Fintype.card ((Fin 3 × Fin 3) × Slot × Slot) = 36 * 3 ^ 2 := Strategy.Slab.card_dual

end Product

/-- The first local limits of the atoms are scalars with weak derivatives in `L²_loc`. -/
theorem AtomData.weak_gradient {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X) (k : Fin 3)
    (h : X) : P.WeakGradient (D.dP k h) fun i => D.d₂P i k h where
  source L := by
    haveI := P.finite_volume (Impulse.cylinder_compact S L) (cylinder_strip L)
    exact (D.dP_square k k h L).1.mono_exponent one_le_two
  square i := fun L => (D.dP_square i k h L).2
  weak i := D.weak_second i k h

/-- The arrays (B9) and (B10) of the bootstrap assumptions are the null forms and the contracted
products of the classical derivatives of the entries of the spatial connection. -/
theorem bootstrap_arrays (S : Strategy.Slab) :
    (∀ a, S.nullA a = nullForm (fun i => S.d i.succ (S.A a.2.1)) (fun i => S.d i.succ (S.A a.2.2))
      a.1.1 a.1.2) ∧
    ∀ a p, S.crossA a p = ∑ l : Fin 3, S.d a.1.1.succ (S.A (l,a.2.1)) p *
      S.d l.succ (S.A (a.1.2,a.2.2)) p := ⟨fun _ => rfl,fun _ _ => rfl⟩

end Curvature.ProductSlab.FixedPhase
