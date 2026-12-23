import Curvature.Recovery.Datum.PotentialWord
import Curvature.Recovery.Order.Faces

/-!
# Recovery of the slice quantities on a slab

Theorem `st:a25-spatial-recovery:estimate`. On every leaf the five summands of `N_m` of order `m`
and `‖d^(m+1)A₀‖₂` are bounded by `‖d^(m+2)B‖₂ + ‖T(d^(m+1)B)‖₂ + D_m`, and the suprema over the
leaves give the first estimate. The second one follows from the elliptic estimate for `d^m(E₀,A₀)`
and the estimate of the curl correction. The bound of `dA₀` has a constant that depends only on
`C_low` and `C_sc`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Optical.FixedFace (Dominated)

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ}

/-! ### The slice sum -/

/-- The five summands of `N_m` of the order `m` on a leaf. -/
def sliceSum (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
  x.jets 2 m x.R + x.jets 2 (m + 1) x.A + x.jets 2 m x.TA + x.jets 2 (m + 2) x.B' +
    x.jets 2 (m + 1) x.TB

/-- The energy of `d^(m+1)B` on a leaf. -/
def leafEnergy (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
  x.jets 2 (m + 2) x.B' + x.norm 2 (Recovery.time x.C (jet x.C (m + 1) x.B'))

/-- The recovery on a leaf. -/
theorem slice_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.sliceSum + x.jets 2 (m + 1) x.A₀) ≲ fun x => x.leafEnergy + x.dataSize := by
  have hZ : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (m + 2) x.B' + x.dataSize) ≲
      fun x => x.leafEnergy + x.dataSize := .of_le fun _ => add_le_add le_self_add le_rfl
  have hs := (spatial_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).trans hZ
  have hA : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (m + 1) x.A) ≲
      fun x => x.leafEnergy + x.dataSize := .le_of (fun _ => le_self_add) hs
  have hR : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 m x.R) ≲
      fun x => x.leafEnergy + x.dataSize := .le_of (fun _ => le_add_self) hs
  have hTA := (time_connection_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).trans hZ
  have hB : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (m + 2) x.B') ≲
      fun x => x.leafEnergy + x.dataSize := .of_le fun _ => le_self_add.trans le_self_add
  have hW : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
      x.norm 2 (Recovery.time x.C (jet x.C (m + 1) x.B'))) ≲
        fun x => x.leafEnergy + x.dataSize := .of_le fun _ => le_add_self.trans le_self_add
  have hT : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (m + 1) x.TB) ≲
      fun x => x.leafEnergy + x.dataSize :=
    .le_of (fun x => x.word_exchange.2) (hW.add ((potential_word_row hm).trans hZ))
  exact ((((hR.add hA).add hTA).add hB).add hT).add ((gradient_row hm).trans hZ)

/-! ### The remainder of order `m` -/

/-- The sum of two arrays as a linear map. -/
def pairSum (κ : Type*) : (κ ⊕ κ → ℝ) →ₗ[ℝ] κ → ℝ :=
  LinearMap.funLeft ℝ ℝ Sum.inl + LinearMap.funLeft ℝ ℝ Sum.inr

/-- `E_m = d^m E₀ + G` -/
theorem error_row (p : ℝ≥0∞) (hp : 1 ≤ p) (i : ℕ)
    {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    (h₁ : (fun x : SpatialLeaf Λ m => x.jets p (m + i) x.pair) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p i x.correction) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i (jetError x.C x.B.B m)) ≲ G := by
  have hE := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_E₀.jet (C := x.C) m
  have hG := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_correction
  have he (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : jetError x.C x.B.B m =
      fun q => pairSum _ (joined (jet x.C m x.E₀) x.correction q) :=
    funext fun q => jetError_split x.B.smooth m q
  refine .le_of (fun x => (congrArg (x.jets p i) (he x)).le)
    ((linear_row (fun x => (hE x).joined (hG x)) (pairSum _) p i).trans
      (joined_row hE hG hp (.le_of (fun x => ?_) h₁) h₂))
  rw [x.jets_jet,add_comm i m]
  exact joined_left p (m + i) x x.E₀ x.A₀

/-- `‖dG‖₃ ≤ C η S`, from the Sobolev inequality. -/
theorem correction_three (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 1 x.correction) ≲ totalSize := by
  have h := correction_first.{u₁,u₂,u₃,u₄} (Λ := Λ) hm
  have h' := correction_second.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)
  refine .le_of (fun x => ?_) ((h'.scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin 1 → Fin 3) × (Fin m → Fin 3) × Fin 3 × Fin 4 × Fin 4)))
  have he := x.grad_jets (3/2) 1 x.correction
  have hs := level_sobolev x.C x.level (x.smooth_correction.jet 1) x.inputs.sobolev
    (.inr ⟨rfl,rfl⟩) ⟨2,by norm_num,by norm_num,h.lt_top (small_finite hm x)⟩
    (he.trans_lt (h'.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m))))
  exact hs.trans_eq (congrArg (fun a => (Fintype.card ((Fin 1 → Fin 3) × (Fin m → Fin 3) × Fin 3 ×
    Fin 4 × Fin 4) : ℝ≥0∞) * (ENNReal.ofReal Λ.scalar * a)) he)

/-- The four norms in the second estimate on a leaf. -/
def remainderSum (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
  x.jets (3/2) 2 (jetError x.C x.B.B m) +
    (x.jets 2 1 (jetError x.C x.B.B m) + x.jets 3 1 (jetError x.C x.B.B m)) +
    x.jets (3/2) (m + 2) x.A₀ + (x.jets 2 (m + 1) x.A₀ + x.jets 3 (m + 1) x.A₀)

/-- `‖d²E_m‖_{3/2} + ‖dE_m‖_{2∩3} + ‖d^(m+2)A₀‖_{3/2} + ‖d^(m+1)A₀‖_{2∩3} ≤ C η (N_m + D_m)` -/
theorem remainder_row (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.remainderSum) ≲ totalSize := by
  have h₀ : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have h₂ := (pair_two.{u₁,u₂,u₃,u₄} (Λ := Λ) hm m le_rfl).trans (small_total hm)
  have h₃ := pair_three.{u₁,u₂,u₃,u₄} (Λ := Λ) hm
  have hs := pair_second.{u₁,u₂,u₃,u₄} (Λ := Λ) hm
  have hA (p : ℝ≥0∞) (i : ℕ) (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
      x.jets p i x.A₀ ≤ x.jets p i x.pair := joined_right p i x x.E₀ x.A₀
  exact .add (.add (.add (error_row (3/2) h₀ 2 hs correction_second)
    (.add (error_row 2 (by norm_num) 1 h₂ ((correction_first hm).trans (small_total hm)))
      (error_row 3 (by norm_num) 1 h₃ (correction_three hm)))) (.le_of (hA _ _) hs))
        (.add (.le_of (hA _ _) h₂) (.le_of (hA _ _) h₃))

end SpatialLeaf

/-! ### The suprema over the leaves -/

namespace SpatialModel

variable {Λ : SpatialConstants} {m : ℕ} (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m)

/-- The leaf of the datum at a time of the cut. -/
abbrev leafAt (s : D.K.interval) : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩

/-- The left cap as a time of the cut. -/
def startTime : D.K.interval := ⟨D.K.left,left_mem_Icc.mpr D.K.le⟩

theorem cut_width : volume D.K.interval.carrier ≤ 1 := (measure_mono D.K.subset).trans D.h.length

/-- The norm `L^∞_t` of an intersection is bounded by a bound on all leaves. -/
theorem meet_le {κ : Type*} [Fintype κ] {U : D.M → κ → ℝ} {ps : List ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ s, (D.h.over D.K).meet U ps s ≤ a) : (D.h.over D.K).mixedMeet U ⊤ ps ≤ a := by
  rw [Leaves.mixedMeet,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall h)

theorem mixed_le {κ : Type*} [Fintype κ] {U : D.M → κ → ℝ} {p a : ℝ≥0∞}
    (h : ∀ s, (D.h.over D.K).slice p U s ≤ a) : (D.h.over D.K).mixed ⊤ p U ≤ a :=
  ((D.h.over D.K).mixed_le_sup D.cut_width ⊤ p U).trans (iSup_le h)

end SpatialModel

open SpatialLeaf SpatialModel in
/-- **Theorem** `st:a25-spatial-recovery:estimate`. With one constant for all data with the fixed
parameters, `N_m + ‖d^(m+1)A₀‖_{L^∞L²} ≤ C (𝓔_m + D_m)` in `[0,∞]` for every family of faces, and
`‖d²E_m‖_{L^∞L^{3/2}} + ‖dE_m‖_{L^∞(L²∩L³)} + ‖d^(m+2)A₀‖_{L^∞L^{3/2}} + ‖d^(m+1)A₀‖_{L^∞(L²∩L³)}`
is at most `C η (N_m + D_m)`. -/
theorem spatial_recovery (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m,
      (∀ [MeasurableSpace D.M] [BorelSpace D.M] (hJ : Long D.J) (Φ : FaceFamily D.I D.g D.t),
        D.h.sizeN D.K D.B m +
            (D.h.over D.K).mixed ⊤ 2 (jet D.C (m + 1) (temporalField D.C)) ≤
          ENNReal.ofReal c * (D.h.sizeE hJ Φ D.K D.B m + D.h.sizeD D.K D.η m)) ∧
      (D.h.over D.K).mixed ⊤ (3/2) (jet D.C 2 (jetError D.C D.B.B m)) +
          (D.h.over D.K).mixedMeet (grad D.C (jetError D.C D.B.B m)) ⊤ [2,3] +
          (D.h.over D.K).mixed ⊤ (3/2) (jet D.C (m + 2) (temporalField D.C)) +
          (D.h.over D.K).mixedMeet (jet D.C (m + 1) (temporalField D.C)) ⊤ [2,3] ≤
        ENNReal.ofReal c * (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)) := by
  by_cases hm : 1 ≤ m
  swap
  · exact ⟨1,le_rfl,fun D => (hm D.datum.order).elim⟩
  have hr : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.h.sizeN x.K x.B (m - 1)) ≲
      fun x => x.Q (m - 1) := sizeN_row (Nat.sub_le m 1)
  obtain ⟨c₀,h₀,hc₀⟩ := hr.bound
  obtain ⟨c₁,h₁,hc₁⟩ := (slice_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).bound
  obtain ⟨c₂,h₂,hc₂⟩ := (remainder_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).bound
  have p₀ : 0 ≤ c₀ := zero_le_one.trans h₀
  have p₁ : 0 ≤ c₁ := zero_le_one.trans h₁
  have p₂ : 0 ≤ c₂ := zero_le_one.trans h₂
  refine ⟨c₀ + 2 * c₁ + 4 * c₂,by linarith,fun D => ⟨?_,?_⟩⟩
  · intro _ _ hJ Φ
    let H : ℝ≥0∞ := ⨆ s : D.K.interval, (D.leafAt s).leafEnergy
    let W : ℝ≥0∞ := H + D.h.sizeD D.K D.η m
    have hs (s : D.K.interval) : (D.leafAt s).sliceSum + (D.leafAt s).jets 2 (m + 1)
        (temporalField D.C) ≤ ENNReal.ofReal c₁ * W :=
      (hc₁ (D.leafAt s)).trans (mul_le_mul_right
        (add_le_add (le_iSup (fun s => (D.leafAt s).leafEnergy) s) le_rfl) _)
    have hN : D.h.sizeN D.K D.B m ≤ ENNReal.ofReal c₀ * W + ENNReal.ofReal c₁ * W := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [FramedSlab.sizeN,Finset.sum_range_succ]
      refine add_le_add ((hc₀ (D.leafAt D.startTime)).trans (mul_le_mul_right ?_ _))
        (iSup_le fun s => le_self_add.trans (hs s))
      rw [Q_of_lt _ (by omega)]
      exact (D.h.sizeD_mono D.η (Nat.sub_le (n + 1) 1)).trans le_add_self
    have hA : (D.h.over D.K).mixed ⊤ 2 (jet D.C (m + 1) (temporalField D.C)) ≤
        ENNReal.ofReal c₁ * W := D.mixed_le fun s => le_add_self.trans (hs s)
    calc _ ≤ (ENNReal.ofReal c₀ * W + ENNReal.ofReal c₁ * W) + ENNReal.ofReal c₁ * W :=
          add_le_add hN hA
      _ = ENNReal.ofReal (c₀ + 2 * c₁) * W := by
          rw [ENNReal.ofReal_add p₀ (by positivity),ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
          (add_le_add le_self_add le_rfl)
  · let S : ℝ≥0∞ := ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)
    have hs (s : D.K.interval) : (D.leafAt s).remainderSum ≤ ENNReal.ofReal c₂ * S := by
      refine (hc₂ (D.leafAt s)).trans_eq ?_
      rw [totalSize,Q_top]
    have hg {p : ℝ≥0∞} (s : D.K.interval) :
        (D.h.over D.K).slice p (grad D.C (jetError D.C D.B.B m)) s =
          (D.leafAt s).jets p 1 (jetError D.C D.B.B m) := ((D.leafAt s).jets_one p _).symm
    have a₁ : (D.h.over D.K).mixed ⊤ (3/2) (jet D.C 2 (jetError D.C D.B.B m)) ≤
        ENNReal.ofReal c₂ * S := D.mixed_le fun s =>
      (le_self_add.trans (le_self_add.trans le_self_add)).trans (hs s)
    have a₂ : (D.h.over D.K).mixedMeet (grad D.C (jetError D.C D.B.B m)) ⊤ [2,3] ≤
        ENNReal.ofReal c₂ * S := D.meet_le fun s => by
      refine le_trans (le_of_eq ?_)
        ((le_add_self.trans (le_self_add.trans le_self_add)).trans (hs s))
      exact congrArg₂ (· + ·) (hg s) ((add_zero _).trans (hg s))
    have a₃ : (D.h.over D.K).mixed ⊤ (3/2) (jet D.C (m + 2) (temporalField D.C)) ≤
        ENNReal.ofReal c₂ * S := D.mixed_le fun s => (le_add_self.trans le_self_add).trans (hs s)
    have a₄ : (D.h.over D.K).mixedMeet (jet D.C (m + 1) (temporalField D.C)) ⊤ [2,3] ≤
        ENNReal.ofReal c₂ * S := D.meet_le fun s => by
      refine le_trans (le_of_eq ?_) (le_add_self.trans (hs s))
      exact congrArg (_ + ·) (add_zero _)
    calc _ ≤ ENNReal.ofReal c₂ * S + ENNReal.ofReal c₂ * S + ENNReal.ofReal c₂ * S +
          ENNReal.ofReal c₂ * S := add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄
      _ = ENNReal.ofReal (4 * c₂) * S := by
          rw [ENNReal.ofReal_mul zero_le_four,ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- **Theorem** `st:a25-spatial-recovery:estimate`, the order `p = 1`. The constant in
`‖dA₀‖_{L^∞(L²∩L³)} ≤ C_base η²` depends only on `C_low` and `C_sc`, not on the order and the other
parameters. -/
theorem spatial_recovery_base (c c' : ℝ) : ∃ b : ℝ, 1 ≤ b ∧
    ∀ {Λ : SpatialConstants} {m : ℕ} (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m),
      Λ.low = c → Λ.scalar = c' →
        (D.h.over D.K).mixedMeet (grad D.C (temporalField D.C)) ⊤ [2,3] ≤
          ENNReal.ofReal (b * D.η ^ 2) := by
  obtain ⟨b,hb,h⟩ := (temporal_source.{u₁,u₂,u₃,u₄} c c').2
  exact ⟨b,hb,fun D hl hs => D.meet_le fun s => h D s hl hs⟩

end Curvature.Recovery
