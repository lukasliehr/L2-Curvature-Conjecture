import Curvature.Recovery.Budgets.WordNorms
import Curvature.Recovery.CapWords.Restart

/-!
# Cap data and finite sizes on a reference product

For Lemma `st:fd179-1:domains`. The low estimates with the constant `C_l` at the size `η` give the
cap data of `st:fm177-1:cap-setting` with `L = 8 C_l` and `C_S = C_H = C_l`. The first bound of (a)
has eight summands, each at most `C_l η`. The qualitative part follows from the classes `ℋ` and `𝒩`
of the fields. With these data the unconditional part of `st:a25-cap-data:restart` gives
`D_j(t) < ∞` for every order and every time. The quantities `N_j` and `J_j` are finite, and
`v = (d(Tn),Tq)` is in `L⁶(dx)` with `dv` in `L²(dx)` on every leaf.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery

open Connection (Mat Setting Skew)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X)
open LowReference (LowEstimates whole)

/-! ### Independent entries -/

section Entries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {ι : Type*} [Fintype ι] {V : ι → M → Mat}

/-- The arrays of the independent entries are bounded by the full arrays. -/
theorem upper_length_le (h : ∀ i p, Skew (V i p)) (p : M) :
    arrayNorm (upper V p) ≤ arrayNorm (matrices V p) ∧
      arrayNorm (grad C (upper V) p) ≤ arrayNorm (grad C (matrices V) p) ∧
      arrayNorm (time C (upper V) p) ≤ arrayNorm (time C (matrices V) p) := by
  have h₀ := jet_upper_le C 0 h p
  rw [jet_zero,jet_zero,jet_zero,jet_zero] at h₀
  exact ⟨h₀.1,words_upper_le C _ h p,h₀.2⟩

end Entries

/-- A pointwise comparison of lengths gives a comparison of the slice norms. -/
theorem Leaves.slice_mono_length {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    {M κ κ' : Type*} [Fintype κ] [Fintype κ'] (ℓ : Leaves J P M) {U : M → κ → ℝ} {V : M → κ' → ℝ}
    (h : ∀ p, arrayNorm (U p) ≤ arrayNorm (V p)) (p : ℝ≥0∞) (s : J) :
    ℓ.slice p U s ≤ ℓ.slice p V s :=
  eLpNorm_mono_real fun _ => (Real.norm_of_nonneg (arrayNorm_nonneg _)).trans_le (h _)

/-! ### The low bounds of the cap data -/

section Low

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} {K η : ℝ}

private theorem init_le {a b c : ℝ≥0∞} (h : a + b ≤ c) : a ≤ c := le_self_add.trans h
private theorem last_le {a b c : ℝ≥0∞} (h : a + b ≤ c) : b ≤ c := le_add_self.trans h

theorem orderedSize_le_cut (P : FramedProduct C 0 S 2) (B : Cartan.Potential I M) (m : ℕ)
    (s : P.J) : P.slab.orderedSize B m s ≤ P.slab.sizeN (whole P) B m := by
  refine le_trans ?_ (P.slab.cutSize_le_sizeN (whole P) B m)
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_iSup (fun s : (whole P).interval =>
    (P.slab.leaves.slice 2 (jet C i (curvatureField C)) ((whole P).cap s) +
      P.slab.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) ((whole P).cap s) +
      P.slab.leaves.slice 2 (jet C i (time C (upper C.spatialA))) ((whole P).cap s) +
      P.slab.leaves.slice 2 (jet C (i + 2) (upper B.B)) ((whole P).cap s) +
      P.slab.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) ((whole P).cap s)))
    ⟨s.val,s.property⟩

/-- The two bounds (a) of the cap data. The first sum has eight summands. -/
theorem cap_low (h : LowEstimates P B Φ K η) (s : P.J) :
    P.slab.leaves.meet (upper C.spatialA) [2,6] s +
        P.slab.leaves.slice 6 (upper fun _ : Unit => C.A 0) s +
        P.slab.leaves.slice 3 (accelerationField C) s +
        P.slab.leaves.meet (grad C (upper B.B)) [2,6] s +
        P.slab.leaves.slice 6 (time C (upper B.B)) s + P.slab.orderedSize B 0 s ≤
      ENNReal.ofReal (8 * K * η) ∧
    P.slab.leaves.slice 2 (grad C (upper fun _ : Unit => C.A 0)) s ≤
      ENNReal.ofReal (8 * K * η ^ 2) := by
  have hK : 0 ≤ K := zero_le_one.trans h.one_le
  have hη := h.positive.le
  have hA (i : Fin 3) (p : M) : Skew (C.spatialA i p) := C.skew p _
  have hA₀ (_ : Unit) (p : M) : Skew (C.A 0 p) := C.skew p _
  have hP := h.product.leaf s
  have hT := h.product.temporal s
  have hW := h.wave.leaf s
  have hs : K * η ^ 2 ≤ K * η :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hη h.small two_ne_zero) hK
  have a₁ (p : ℝ≥0∞) (hp : p ∈ [2,3,6]) :
      P.slab.leaves.slice p (upper C.spatialA) s ≤ ENNReal.ofReal (K * η) :=
    ((P.slab.leaves.slice_mono_length (fun q => (upper_length_le C hA q).1) p s).trans
      (P.slab.leaves.slice_le_meet hp s)).trans (last_le (init_le (init_le (init_le (init_le
        (init_le (init_le (init_le hP))))))))
  have a₂ : P.slab.leaves.slice 6 (upper fun _ : Unit => C.A 0) s ≤ ENNReal.ofReal (K * η) :=
    ((P.slab.leaves.slice_mono_length (fun q => (upper_length_le C hA₀ q).1) 6 s).trans
      (P.slab.leaves.slice_le_meet (ps := [4,6]) (by simp) s)).trans
        ((init_le (init_le hT)).trans (ENNReal.ofReal_le_ofReal hs))
  have a₃ : P.slab.leaves.slice 3 (accelerationField C) s ≤ ENNReal.ofReal (K * η) :=
    (P.slab.leaves.slice_le_meet (ps := [2,3,6,⊤]) (by simp) s).trans
      (last_le (init_le (init_le (init_le (init_le hP)))))
  have a₄ (p : ℝ≥0∞) (hp : p ∈ [2,6]) :
      P.slab.leaves.slice p (grad C (upper B.B)) s ≤ ENNReal.ofReal (K * η) :=
    ((P.slab.leaves.slice_mono_length (fun q => (upper_length_le C B.skew q).2.1) p s).trans
      (P.slab.leaves.slice_le_meet hp s)).trans (init_le (init_le (init_le hW)))
  have a₅ : P.slab.leaves.slice 6 (time C (upper B.B)) s ≤ ENNReal.ofReal (K * η) :=
    (P.slab.leaves.slice_mono_length (fun q => (upper_length_le C B.skew q).2.2) 6 s).trans
      (last_le (init_le (init_le hW)))
  have a₆ : P.slab.orderedSize B 0 s ≤ ENNReal.ofReal (K * η) :=
    (orderedSize_le_cut P B 0 s).trans (init_le h.wave.energy)
  constructor
  · have he : ENNReal.ofReal (8 * K * η) = ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) +
        ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) + (ENNReal.ofReal (K * η) +
          ENNReal.ofReal (K * η)) + ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) := by
      rw [mul_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
      ring
    simp only [Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [he]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (a₁ 2 (by simp)) (a₁ 6 (by simp))) a₂) a₃)
        (add_le_add (a₄ 2 (by simp)) (a₄ 6 (by simp)))) a₅) a₆
  · refine ((P.slab.leaves.slice_mono_length (fun q => (upper_length_le C hA₀ q).2.1) 2 s).trans
      (P.slab.leaves.slice_le_meet (ps := [2,3]) (by simp) s)).trans
        ((last_le (init_le hT)).trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith [mul_nonneg hK (sq_nonneg η)]

end Low

end Curvature.Recovery
