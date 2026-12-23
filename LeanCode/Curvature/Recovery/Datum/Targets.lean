import Curvature.Recovery.Datum.ScreenTime

/-!
# Slice and section derivatives of the three targets

Lemma `st:fd178-1:targets`. For an entry `ψ` of `d^(j+1) B`, `d^j A` or `d^j TB` the slice norms of
`dψ` are summands of `N_j`. The section derivative is part of the flux in the energy for the first
target and is `st:fd178-1:screen-time` for the third. For the second, `d_J A = curl (d_J B) + E_J`,
where the curl is a fixed sum of entries of `d^(j+1) B` and `dE_J` has a trace in `L²(H)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m j : ℕ}

/-- The array `E_J` over all the words `J` of length `j` -/
abbrev remainderArray (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ) := jetError x.C x.B.B j

theorem smooth_remainderArray (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ) :
    SmoothArray x.I (x.remainderArray j) := jetError_smooth x.C x.B.smooth j

/-- The norms of `dE_J` and `d²E_J` on the leaves cost `η H_j`. -/
theorem error_slices (hj : j ≤ m) : (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    x.P.slab.sizeR x.K x.B j) ≲ fun x => ENNReal.ofReal x.η * x.H' j := by
  rcases Nat.eq_zero_or_pos j with rfl | h₁
  · refine .of_real κ.low fun x => ((le_self_add.trans le_self_add).trans le_self_add).trans
      (x.datum.remainder.trans ?_)
    rw [ENNReal.ofReal_mul low_nonneg,sq,ENNReal.ofReal_mul x.datum.positive.le]
    exact mul_le_mul_right (mul_le_mul_right ((x.eta_le_D 0).trans le_add_self) _) _
  · refine .of_real κ.spatial fun x => le_self_add.trans ((x.datum.spatial j h₁ hj).trans_eq ?_)
    rw [ENNReal.ofReal_mul (zero_le_one.trans κ.one_le_spatial),mul_assoc]
    rfl

/-- The trace of `dE_J` in `L²(H)`. -/
theorem error_trace (hj : j ≤ m) : FaceBound 2 1
    (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.remainderArray j)
      fun x => ENNReal.ofReal x.η * x.H' j := by
  have hs := fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.smooth_remainderArray j
  have h₁ : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  exact .two hs
    (.of_meet (ps := [2,3]) hs one_le_two (by simp) ((error_slices hj).le_of fun x => le_self_add))
    (.of_mixed hs h₁ ((error_slices hj).le_of fun x => le_add_self))

theorem epsilon_le (i k l : Fin 3) : |WeylArray.epsilon i k l| ≤ 1 := by
  unfold WeylArray.epsilon
  split_ifs <;> norm_num

section Point

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) (w : Fin j → Fin 3)

/-- The section derivative of an entry is part of the one of the array. -/
theorem screen_entry {ι : Type*} [Fintype ι] (U : x.M → ι → ℝ) (b : ι) (p : x.M) :
    arrayNorm (screenArray x.C (x.null y) (single fun q => U q b) p) ≤
      arrayNorm (screenArray x.C (x.null y) U p) :=
  sub_length (e := fun a : Fin 3 × Unit => (a.1,b))
    (fun _ _ h => Prod.ext (Prod.ext_iff.mp h).1 rfl)
      (screenArray x.C (x.null y) U p)

/-- The section derivatives of the entries of `curl (d_J B)`. -/
theorem screen_curl (b : Fin 3 × Fin 4 × Fin 4) (p : x.M) :
    arrayNorm (screenArray x.C (x.null y) (single fun q => curl x.C (fun q c =>
      dW x.C (List.ofFn w) (fun z => x.B' z c) q) q b) p) ≤
        27 * arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p) := by
  let f (k : Fin 3 × Fin 3) (q : x.M) : ℝ :=
    jet x.C (j + 1) x.B' q (Fin.cons k.1 w,k.2,b.2)
  have hf (k) : SmoothScalar x.I (f k) := x.smooth_B'.jet (C := x.C) (j + 1) _
  have he : (fun q => curl x.C (fun q c => dW x.C (List.ofFn w) (fun z => x.B' z c) q) q b) =
      ∑ k : Fin 3 × Fin 3, WeylArray.epsilon b.1 k.1 k.2 • f k := by
    funext q
    rw [Finset.sum_apply,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact congrArg (WeylArray.epsilon b.1 k l * ·)
      (congrFun (x.next_entry w x.B' (l,b.2) (k,())) q)
  have ha (a : Fin 3 × Unit) : |screenArray x.C (x.null y) (single fun q => curl x.C (fun q c =>
      dW x.C (List.ofFn w) (fun z => x.B' z c) q) q b) p a| ≤
        9 * arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p) := by
    rw [he,screenArray_sum x.C (x.null y) _ hf]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p)) fun k _ => ?_).trans_eq ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (epsilon_le _ _ _)).trans ?_
      exact entry_length (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p)
        (a.1,(Fin.cons k.1 w,k.2,b.2))
    · rw [Finset.sum_const,nsmul_eq_mul]
      norm_num
  refine (Strategy.norm_le_sum _).trans ((Finset.sum_le_sum fun a _ => ha a).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  norm_num
  ring

/-- The pointwise bound for an entry of `d^j A`. -/
theorem screen_spatial (b : Fin 3 × Fin 4 × Fin 4) (p : x.M) :
    arrayNorm (screenArray x.C (x.null y)
      (single (dW x.C (List.ofFn w) fun q => x.A q b)) p) ≤
        27 * arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p) +
          arrayNorm (jet x.C 1 (x.remainderArray j) p) := by
  let c (q : x.M) : ℝ := curl x.C (fun q c => dW x.C (List.ofFn w) (fun z => x.B' z c) q) q b
  let r (q : x.M) : ℝ := x.remainderArray j q (w,b)
  have hc : SmoothArray x.I (single c) := fun _ =>
    SmoothArray.curl (C := x.C) (fun a => dW_smooth x.C (List.ofFn w) (x.smooth_B' a)) b
  have hr : SmoothArray x.I (single r) := fun _ => x.smooth_remainderArray j (w,b)
  have he : single (dW x.C (List.ofFn w) fun q => x.A q b) = single c + single r := by
    funext q a
    exact (add_sub_cancel (c q) (dW x.C (List.ofFn w) (fun q => x.A q b) q)).symm
  rw [he]
  refine (screen_add_le x.C (x.null y) hc hr p).trans (add_le_add (x.screen_curl y w b p) ?_)
  refine (x.screen_entry y (x.remainderArray j) (w,b) p).trans
    ((screen_le_grad x.C (x.null y) _ p).trans_eq (jet_one x.C p).symm)

end Point

/-- A function bounded by `c r + d s` in `L^p`. -/
theorem combined_norm {M : Type*} [MeasurableSpace M] {μ : Measure M} {f r s : M → ℝ} {c d : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : AEStronglyMeasurable r μ)
    (hs : AEStronglyMeasurable s μ) (h : ∀ x, ‖f x‖ ≤ c * r x + d * s x) :
    eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm r p μ + ENNReal.ofReal d * eLpNorm s p μ := by
  have hm {a : ℝ} (ha : 0 ≤ a) (u : M → ℝ) :
      eLpNorm (fun x => a * u x) p μ = ENNReal.ofReal a * eLpNorm u p μ := by
    rw [← Real.enorm_of_nonneg ha]
    exact eLpNorm_const_smul a u p μ
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le (hr.const_mul c) (hs.const_mul d) hp).trans
    (le_of_eq ?_))
  rw [hm hc,hm hd]

/-- The section derivatives of the entries of `d^j A`. -/
theorem screen_spatial_row (hj : j ≤ m) : (fun z : Slot.{u₁,u₂,u₃} κ m j =>
    z.1.1.faceNorm z.1.2 2 (screenArray z.1.1.C (z.1.1.null z.1.2) (single
      (dW z.1.1.C (List.ofFn z.2.1) fun q => z.1.1.A q z.2.2)))) ≲ fun z => z.1.1.Z j := by
  have h₁ : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.energy j) ≲ fun z => z.1.1.Z j :=
    .of_le fun z => le_self_add
  have h₂ : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.faceNorm z.1.2 2
      (jet z.1.1.C 1 (z.1.1.remainderArray j))) ≲ fun z => z.1.1.Z j :=
    ((error_trace hj).comp fun z : Slot.{u₁,u₂,u₃} κ m j => z.1).le_right
      fun z => z.1.1.eta_H_le_Z
  refine .le_of (fun z => ?_) ((h₁.scale 27).add h₂)
  obtain ⟨⟨x,y⟩,w,b⟩ := z
  have hB : SmoothArray x.I (jet x.C (j + 1) x.B') := x.smooth_B'.jet (j + 1)
  have hE : SmoothArray x.I (jet x.C 1 (x.remainderArray j)) := (x.smooth_remainderArray j).jet 1
  have h := combined_norm (c := 27) (d := 1) one_le_two (by norm_num) zero_le_one
    (x.face_measurable y (screenArray_smooth x.C (x.null y) hB)) (x.face_measurable y hE)
    fun p => (Real.norm_of_nonneg (arrayNorm_nonneg (screenArray x.C (x.null y)
      (single (dW x.C (List.ofFn w) fun q => x.A q b)) p))).trans_le
        ((x.screen_spatial y w b p).trans_eq (by rw [one_mul]))
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.trans (add_le_add (mul_le_mul_right (x.flux_le y j).2 _) le_rfl)

/-- The slice norms of the derivatives of an entry of `d^j U`. -/
theorem entry_slices (x : ForcingModel.{u₁,u₂,u₃} κ m) {ι : Type*} [Fintype ι] (U : x.M → ι → ℝ)
    (w : Fin j → Fin 3) (b : ι) {a : ℝ≥0∞} (h : ∀ s, x.leaves.slice 2 (jet x.C (j + 1) U) s ≤ a) :
    x.leaves.mixed ⊤ 2 (grad x.C (single (dW x.C (List.ofFn w) fun q => U q b))) ≤ a := by
  refine (x.leaves.mixed_le_sup x.width_le ⊤ 2 _).trans (iSup_le fun s => le_trans ?_ (h s))
  refine eLpNorm_mono_real fun z => ?_
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  refine le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_))
    (sub_length (next_injective w b) _)
  exact congrFun (x.next_entry w U b a) (x.leaves.map s z)

/-- The scalar entries of `d^(j+1) B`, `d^j A` and `d^j TB`. -/
def targets (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ) : Set (x.M → ℝ) :=
  {ψ | ∃ (W : List (Fin 3)) (l : Fin 3) (α β : Fin 4),
    (W.length = j + 1 ∧ ψ = dW x.C W fun q => x.B.B l q α β) ∨
    (W.length = j ∧ ψ = dW x.C W fun q => x.C.A l.succ q α β) ∨
    (W.length = j ∧ ψ = dW x.C W (x.C.T fun q => x.B.B l q α β))}

theorem exists_word {W : List (Fin 3)} {n : ℕ} (h : W.length = n) :
    ∃ w : Fin n → Fin 3, W = List.ofFn w := by
  subst h
  exact ⟨W.get,(List.ofFn_get W).symm⟩

/-- **Lemma** `st:fd178-1:targets`. The first bound has the constant one. In the second bound one
constant serves all data, all faces, all `j ≤ m` and all the entries. -/
theorem target_bounds (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ), j ≤ m → ∀ ψ ∈ x.targets j,
      x.leaves.mixed ⊤ 2 (grad x.C (single ψ)) ≤ x.N j ∧
      ⨆ y : FaceLabel, eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y) ≤
        ENNReal.ofReal c * x.Z j := by
  obtain ⟨c₁,hc₁,h₁⟩ := screen_receiver.{u₁,u₂,u₃} κ m
  have key (j : Fin (m + 1)) := (screen_spatial_row.{u₁,u₂,u₃} (κ := κ)
    (Nat.lt_succ_iff.mp j.isLt)).bound
  choose c _ h using key
  obtain ⟨c₂,hc₂⟩ := Finite.exists_le c
  refine ⟨max c₁ c₂,hc₁.trans (le_max_left _ _),fun x j hj ψ hψ => ?_⟩
  have hs := x.P.slab.slice_le_sizeN (K := x.K) (B := x.B) (le_refl j)
  obtain ⟨W,l,α,β,⟨hW,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hψ
  · obtain ⟨w,rfl⟩ := exists_word hW
    refine ⟨x.entry_slices x.B' w (l,α,β) fun s => (le_add_self.trans le_self_add).trans (hs s),
      iSup_le fun y => ?_⟩
    have he : dW x.C (List.ofFn w) (fun q => x.B.B l q α β) =
        fun q => jet x.C (j + 1) x.B' q (w,l,α,β) := (funext fun q => jet_apply x.C _ q w _).symm
    rw [section_length,he]
    refine (x.faceNorm_mono y (x.screen_entry y (jet x.C (j + 1) x.B') (w,l,α,β))).trans ?_
    exact (((x.flux_le y j).2.trans le_self_add).trans (le_of_eq (one_mul _).symm)).trans
      (mul_le_mul_left (ENNReal.one_le_ofReal.mpr (hc₁.trans (le_max_left _ _))) _)
  · refine ⟨?_,iSup_le fun y => ?_⟩
    · have := x.entry_slices x.A W.get (l,α,β) fun s =>
        (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans (hs s)
      rwa [List.ofFn_get] at this
    · have h' := h ⟨W.length,Nat.lt_succ_of_le hj⟩ ((x,y),W.get,(l,α,β))
      rw [section_length]
      simp only [List.ofFn_get] at h'
      exact h'.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal ((hc₂ _).trans (le_max_right _ _))) _)
  · refine ⟨?_,iSup_le fun y => (h₁ x y W l α β hj).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩
    have := x.entry_slices x.TB W.get (l,α,β) fun s => le_add_self.trans (hs s)
    rwa [List.ofFn_get] at this

end Curvature.Recovery.ForcingModel
