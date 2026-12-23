import Curvature.Coulomb.Data.SlotArrays
import Curvature.LowReference.LowBounds
import Curvature.Recovery.Datum.SpatialRecovery
import Curvature.Recovery.Order.TemporalInverse
import Curvature.Recovery.Remainder.Defect
import Curvature.Recovery.Remainder.Interval

/-!
# Spatial and temporal recovery on a cut

Lemma `st:fd179-1:recovery`. The low estimates with the constant `C_l` give on every cut of
positive length the data of `st:fd175-1:spatial-data` and `st:fd176-1:data` with
`C₀ = C_low = 20 C_l`, `C_sc = C_l` and the lower order numbers `3 C_j`. The threshold for `η` is
the one of the temporal inverse at `C₀` and `C_sc`, so it is chosen before the order. Then the
recovery theorems bound `N_m`, `X_m`, `Y_m`, `V_m` and `V_m(v)` on the cut. The volumes of the
leaves are at most `2^(3/2) dx`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open LowReference (LowEstimates whole)

/-- The parameters `C₀ = C_low = 20 C_l`, `C_sc = C_l` and `3 C_j` of the recovery on a cut. -/
def cutConstants {c : ℝ} (hc : 1 ≤ c) (Cj : ℕ → ℝ) : SpatialConstants where
  zero := 20 * c
  low := 20 * c
  scalar := c
  step i := max 1 (3 * Cj i)
  one_le_zero := by linarith
  one_le_low := by linarith
  one_le_scalar := hc
  one_le_step _ := le_max_left _ _

section Cut

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

theorem FramedSlab.LeafBounds.mono {J : Time.Interval} {P : J → Type*}
    [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
    [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
    [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
    {h : FramedSlab C J P j} {B : Cartan.Potential I M} {K K' ε : ℝ} (F : h.LeafBounds B K ε)
    (hK : K ≤ K') (hε : 0 ≤ ε) : h.LeafBounds B K' ε := by
  have h₁ : ENNReal.ofReal (K * ε) ≤ ENNReal.ofReal (K' * ε) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hε)
  have h₂ : ENNReal.ofReal (K * ε ^ 2) ≤ ENNReal.ofReal (K' * ε ^ 2) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (sq_nonneg ε))
  exact ⟨fun s => (F.connection s).trans h₁,fun s => (F.energy s).trans h₁,
    fun s => (F.error s).trans h₂,fun s => (F.temporal s).trans h₁,
    fun s => (F.acceleration s).trans h₁⟩

variable {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M} {Φ : FaceFamily I g t}
  {c η : ℝ} {K : ClosedCut P.J} {m : ℕ} {Cj : ℕ → ℝ}

/-- The volume of a leaf is at most `2^(3/2) dx`. -/
theorem FramedProduct.leaf_volume_le (P : FramedProduct C 0 S 2) (s : P.J) :
    volumeMeasure (C.spatial (P.slab.level s)) ≤ ENNReal.ofReal (2 ^ (3/2:ℝ)) • volume := by
  refine (Coulomb.volume_comparison _ one_le_two fun x v => ?_).1
  rw [(P.coordinates (P.leaf s x)).2.2 s]
  exact P.comparable s.val s.property x v

theorem sizeN_whole (P : FramedProduct C 0 S 2) (B : Cartan.Potential I M) (K : ClosedCut P.J)
    (m : ℕ) : P.slab.sizeN K B m ≤ P.slab.sizeN (whole P) B m :=
  Finset.sum_le_sum fun _ _ => iSup_le fun s =>
    le_iSup_of_le (⟨s.val,K.subset s.property⟩ : (whole P).interval) le_rfl

/-- The data of `st:fd175-1:spatial-data` on a cut of positive length. -/
theorem spatial_cut (h : LowEstimates P B Φ c η) (hK : K.left < K.right) (hm : 1 ≤ m)
    (hC : ∀ i, 1 ≤ i → i < m → 1 ≤ Cj i) (hN : P.slab.sizeN K B m < ⊤)
    (hD : P.slab.sizeD K η m < ⊤) (hl : ∀ i, 1 ≤ i → i < m →
      P.slab.sizeN K B i ≤ ENNReal.ofReal (Cj i) * P.slab.sizeD K η i ∧
      (P.slab.over K).mixedMeet (jet C (i + 1) (temporalField C)) ⊤ [2,3] ≤
        ENNReal.ofReal (Cj i * η) * P.slab.sizeD K η i) :
    SpatialDatum P.slab K P.chart B (cutConstants h.one_le Cj) m η := by
  have hc := h.one_le
  have h₀ := h.positive.le
  have h₁ : ENNReal.ofReal (c * η) ≤ ENNReal.ofReal (20 * c * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀)
  have h₂ : ENNReal.ofReal (c * η ^ 2) ≤ ENNReal.ofReal (20 * c * η) := by
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [h.small,mul_nonneg (zero_le_one.trans hc) h₀]
  refine ⟨hm,h.positive,h.small,hK,P.comparable,h.normalized,
    h.leafBounds.mono (by change _ ≤ 20 * c; linarith) h₀,fun s => (h.leaf s).inputs,⟨hN,hD⟩,
    ?_,?_,?_,fun i hi hi' => ?_⟩
  · refine le_trans ?_ ((h.product.leaf K.start).trans h₁)
    simp only [add_assoc]
    exact le_self_add
  · exact ((sizeN_whole P B K 0).trans (le_self_add.trans h.wave.energy)).trans h₁
  · exact time_essential_le fun s => ((le_add_self.trans le_self_add).trans
      (h.product.temporal (K.interval.inclusion K.subset s))).trans h₂
  · have h₃ := hC i hi hi'
    refine (add_le_add (hl i hi hi').1 (hl i hi hi').2).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add (by linarith) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _))) _
    nlinarith [h.small]

/-- The boost entries `v_b = d(Tn)` and the gradient of `Tn` have the same length. -/
theorem boostField_length (C : Setting I g t) (p : M) :
    arrayNorm (boostField C p) = arrayNorm (grad C (lapseField C) p) :=
  DivCurl.arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit).symm (grad C (lapseField C) p)

/-- The data of `st:fd176-1:data` on a cut of positive length. -/
theorem temporal_cut (h : LowEstimates P B Φ c η)
    (hs : SpatialDatum P.slab K P.chart B (cutConstants h.one_le Cj) m η)
    (h₆ : ∀ s : K.interval,
      MemLp (fun x => arrayNorm (temporalVector C ((P.slab.over K).map s x))) 6 volume)
    (h₂ : ∀ s : K.interval,
      MemLp (fun x => arrayNorm (grad C (temporalVector C) ((P.slab.over K).map s x))) 2 volume)
    (hv : ∀ i, 1 ≤ i → i < m →
      P.slab.sizeV₁ K i ≤ ENNReal.ofReal (Cj i * η) * P.slab.sizeD K η i) :
    TemporalDatum P.slab K P.chart B (cutConstants h.one_le Cj) m η := by
  have hc := h.one_le
  have h₀ := h.positive.le
  have h₁ : ENNReal.ofReal (c * η) ≤ ENNReal.ofReal (20 * c * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀)
  have hμ (s : K.interval) : (P.slab.over K).measure s ≤ ENNReal.ofReal (2 ^ (3/2:ℝ)) • volume :=
    P.leaf_volume_le (K.interval.inclusion K.subset s)
  refine { hs with
    common := rfl
    lapse := fun s x => P.lapse_range _
    acceleration := fun s => ?_
    bounds := fun s => (h.leaf _).bounds
    six := fun s => ((h₆ s).of_measure_le_smul ENNReal.ofReal_ne_top (hμ s)).2
    two := fun s => ((h₂ s).of_measure_le_smul ENNReal.ofReal_ne_top (hμ s)).2
    boost := fun s => ?_
    vector := fun i hi hi' => ?_ }
  · refine le_trans ?_ ((h.product.leaf (K.interval.inclusion K.subset s)).trans h₁)
    exact (P.slab.leaves.slice_le_meet (by simp) _).trans (le_add_self.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))
  · refine le_trans (le_of_eq ?_) ((le_add_self.trans
      (h.product.leaf (K.interval.inclusion K.subset s))).trans h₁)
    simp only [Leaves.meet,Leaves.slice,boostField_length]
    rfl
  · rw [P.slab.sizeQ_lt hi']
    refine (hv i hi hi').trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_right ?_ h₀
    change Cj i ≤ max 1 (3 * Cj i)
    rcases le_total (Cj i) 0 with hn | hn
    · exact hn.trans (zero_le_one.trans (le_max_left _ _))
    · exact le_trans (by linarith) (le_max_right _ _)

end Cut

/-! ### The recovery -/

/-- **Lemma** `st:fd179-1:recovery`. The threshold `ρ` is chosen after `C_l`, and the constants
`C_sp = c₁` and `C'_m = c₂` after `C_l`, `m` and the numbers `C_j` with `1 ≤ j < m`. The face norm
in `𝓔_m` can be infinite. The memberships of `v = (d(Tn),Tq)` are those of `L⁶(dx)` and `L²(dx)`
on the leaves of the cut. -/
theorem cut_recovery {c : ℝ} (hc : 1 ≤ c) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ Cj : ℕ → ℝ, (∀ i, 1 ≤ i → i < m → 1 ≤ Cj i) →
      ∃ c₁ c₂ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
        ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E]
          [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
          [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
          {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
          {C : Setting I g t} {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
          {Φ : FaceFamily I g t} {η : ℝ}, LowEstimates P B Φ c η → η ≤ ρ →
        ∀ K : ClosedCut P.J, K.left < K.right →
          P.slab.sizeN K B m < ⊤ → P.slab.sizeD K η m < ⊤ →
          (∀ s : K.interval, MemLp (fun x =>
            arrayNorm (temporalVector C ((P.slab.over K).map s x))) 6 volume) →
          (∀ s : K.interval, MemLp (fun x =>
            arrayNorm (grad C (temporalVector C) ((P.slab.over K).map s x))) 2 volume) →
          (∀ i, 1 ≤ i → i < m →
            P.slab.sizeN K B i ≤ ENNReal.ofReal (Cj i) * P.slab.sizeD K η i ∧
            (P.slab.over K).mixedMeet (jet C (i + 1) (temporalField C)) ⊤ [2,3] +
              P.slab.sizeV₁ K i ≤ ENNReal.ofReal (Cj i * η) * P.slab.sizeD K η i) →
          P.slab.sizeN K B m ≤
            ENNReal.ofReal c₁ * (P.slab.sizeE P.long Φ K B m + P.slab.sizeD K η m) ∧
          P.slab.sizeX K B m + P.slab.sizeY K B m + P.slab.sizeV₀ K m + P.slab.sizeV₁ K m ≤
            ENNReal.ofReal (c₂ * η) * (P.slab.sizeN K B m + P.slab.sizeD K η m) := by
  obtain ⟨ρ,hρ,hρ₁,hi⟩ := temporal_inverse.{u₁,u₂,u₃,0} (C₀ := 20 * c) (Cs := c) (by linarith) hc
  refine ⟨ρ,hρ,hρ₁,fun {m} hm Cj hC => ?_⟩
  let Λ := cutConstants hc Cj
  obtain ⟨a,ha,h₁⟩ := spatial_recovery.{u₁,u₂,u₃,0} Λ m
  obtain ⟨b,hb,h₂⟩ := temporal_remainder_slab.{u₁,u₂,u₃,0} Λ m
  obtain ⟨d,hd,h₃⟩ := hi hm Λ.step fun i _ _ => Λ.one_le_step i
  refine ⟨a,a + b + d,ha,by linarith,?_⟩
  intro E H M _ _ _ _ _ _ _ _ I _ g t C S P B Φ η h hη K hK hN hD h₆ hg hl
  have hs : SpatialDatum P.slab K P.chart B Λ m η := spatial_cut h hK hm hC hN hD
    fun i hi hi' => ⟨(hl i hi hi').1,le_self_add.trans (hl i hi hi').2⟩
  have ht : TemporalDatum P.slab K P.chart B Λ m η := temporal_cut h hs h₆ hg
    fun i hi hi' => le_add_self.trans (hl i hi hi').2
  let D : TemporalModel.{u₁,u₂,u₃,0} Λ m :=
    { C := C, h := P.slab, K := K, chart := P.chart, B := B, η := η, datum := hs, temporal := ht }
  obtain ⟨k₁,k₂⟩ := h₁ D.toSpatialModel
  have k₃ := (h₂ D.toSpatialModel).1
  have k₄ := h₃ D rfl rfl (fun _ _ _ => rfl) hη
  refine ⟨le_self_add.trans (k₁ P.long Φ),?_⟩
  let W := P.slab.sizeN K B m + P.slab.sizeD K η m
  have h₀ := h.positive.le
  have hx (r : ℝ) (hr : 1 ≤ r) : ENNReal.ofReal r * (ENNReal.ofReal η * W) =
      ENNReal.ofReal (r * η) * W := by
    rw [ENNReal.ofReal_mul (by linarith),mul_assoc]
  have e₁ : (P.slab.over K).mixedMeet (jet C 1 (jetError C B.B m)) ⊤ [2,3] =
      (P.slab.over K).mixedMeet (grad C (jetError C B.B m)) ⊤ [2,3] := by
    refine congrArg (eLpNorm · ⊤ _) (funext fun s => ?_)
    simp only [Leaves.meet,Leaves.slice,jet_one]
  have kX : P.slab.sizeX K B m ≤ ENNReal.ofReal (a * η) * W := by
    rw [← hx a ha]
    refine le_trans (le_of_eq ?_) k₂
    rw [FramedSlab.sizeX,FramedSlab.sizeR,e₁]
    change _ = (P.slab.over K).mixed ⊤ (3/2) (jet C 2 (jetError C B.B m)) +
      (P.slab.over K).mixedMeet (grad C (jetError C B.B m)) ⊤ [2,3] +
      (P.slab.over K).mixed ⊤ (3/2) (jet C (m + 2) (temporalField C)) +
      (P.slab.over K).mixedMeet (jet C (m + 1) (temporalField C)) ⊤ [2,3]
    ring
  have kY : P.slab.sizeY K B m ≤ ENNReal.ofReal (b * η) * W := by
    rw [← hx b hb]
    refine le_trans (le_of_eq ?_) k₃
    rw [FramedSlab.sizeY]
    change _ = (P.slab.over K).mixedMeet (jet C m (errorRate C B)) ⊤ [2,3] +
      (P.slab.over K).mixed ⊤ (3/2) (jet C (m + 1) (errorRate C B)) +
      (P.slab.over K).mixed ⊤ 3 (time C (jetError C B.B m))
    ring
  have hr : ENNReal.ofReal ((a + b + d) * η) =
      ENNReal.ofReal (a * η) + ENNReal.ofReal (b * η) + ENNReal.ofReal (d * η) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  rw [add_assoc,hr,add_mul,add_mul]
  exact add_le_add (add_le_add kX kY) k₄

/-- The recovery on the cuts of a recovery interval of `st:fd179-1:interval` with a lower-order
bound at the order `m`. The constants depend on the numerical bounds only through `C_l`. -/
theorem interval_recovery {c : ℝ} (hc : 1 ≤ c) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ Cj : ℕ → ℝ, (∀ i, 1 ≤ i → i < m → 1 ≤ Cj i) →
      ∃ c₁ c₂ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ ∀ {κ : IntervalConstants}, κ.low = c →
        ∀ x : IntervalModel.{u₁,u₂,u₃} κ, x.LowerBound m Cj → x.η ≤ ρ →
        ∀ K : ClosedCut x.P.J, K.left < K.right →
          x.P.slab.sizeN K x.B m ≤ ENNReal.ofReal c₁ *
            (x.P.slab.sizeE x.P.long x.Φ K x.B m + x.P.slab.sizeD K x.η m) ∧
          x.P.slab.sizeX K x.B m + x.P.slab.sizeY K x.B m + x.P.slab.sizeV₀ K m +
              x.P.slab.sizeV₁ K m ≤ ENNReal.ofReal (c₂ * x.η) *
            (x.P.slab.sizeN K x.B m + x.P.slab.sizeD K x.η m) := by
  obtain ⟨ρ,h₁,h₂,h₃⟩ := cut_recovery.{u₁,u₂,u₃} hc
  refine ⟨ρ,h₁,h₂,fun hm Cj hC => ?_⟩
  obtain ⟨c₁,c₂,k₁,k₂,hk⟩ := h₃ hm Cj hC
  refine ⟨c₁,c₂,k₁,k₂,fun {κ} hκ x hl hη K hK => ?_⟩
  have d := x.datum
  refine hk (hκ ▸ d.low) hη K hK (d.finite_fields K _).1 ((d.finite_fields K _).2 K.start)
    (fun s => d.vector_six _) (fun s => d.vector_two _) fun i hi hi' => ?_
  obtain ⟨e₁,e₂⟩ := hl i hi hi' K hK
  refine ⟨(le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans e₁,?_⟩
  refine le_trans ?_ (le_self_add.trans e₂)
  rw [add_comm]
  exact add_le_add le_add_self (le_add_self.trans le_self_add)

end Curvature.Recovery
