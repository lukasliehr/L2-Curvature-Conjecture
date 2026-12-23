import Curvature.Coulomb.Data.SlotArrays
import Curvature.Coulomb.Data.TransportBounds
import Curvature.Coulomb.Window.ClassDerivative

/-!
# A moving tensor norm as a fixed `L²` norm

Lemma `st:fd042-1:fixed-energy`. The components of a tensor in the Fermi frame have the length of
the tensor as square-sum norm, and the leaf measure does not depend on time. The components are a
smooth function of the frame matrix applied to the coordinate array, so they form a path of class
`C¹` in the fixed space. Each slot costs the length `n|k|` of the endomorphism in the equation.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Observer (OrthoFrame)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_contract arrayNorm_reindex)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}

section Slots

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {p : M}
    {b : Basis (Fin 3) ℝ (TangentSpace I p)} (hb : OrthoFrame (g p).toBilinForm b)
include hb

/-- Replacing one slot by the values of a map L costs the square sum of the entries of L. -/
theorem arrayNorm_slot (U : Field M V i) (m : Fin i)
    (L : TangentSpace I p → TangentSpace I p) :
    arrayNorm (fun K : Fin i → Fin 3 => ‖U p (update (b ∘ K) m (L (b (K m))))‖) ≤
      arrayNorm (fun q : Fin 3 × Fin 3 => g p (L (b q.1)) (b q.2)) * length hg U p := by
  let S : Fin 3 × Fin 3 → ℝ := fun q => g p (L (b q.1)) (b q.2)
  let e := (Equiv.funSplitAt m (Fin 3)).symm
  let D : Fin 3 × ({j // j ≠ m} → Fin 3) → V := fun q => U p (b ∘ e q)
  have hm (a : Fin 3) (r : {j // j ≠ m} → Fin 3) : e (a,r) m = a := by simp [e]
  have hu (a c : Fin 3) (r : {j // j ≠ m} → Fin 3) : update (e (a,r)) m c = e (c,r) := by
    funext j
    rcases eq_or_ne j m with rfl | hj
    · rw [update_self,hm]
    · rw [update_of_ne hj]
      simp [e,hj]
  have hv (v : TangentSpace I p) (K : Fin i → Fin 3) : U p (update (b ∘ K) m v) =
      ∑ c, g p v (b c) • U p (b ∘ update K m c) := by
    have he : v = ∑ c, g p v (b c) • b c := by
      conv_lhs => rw [← b.sum_repr v]
      exact Finset.sum_congr rfl fun c _ => congrArg (· • b c) (hb.coord v c).symm
    conv_lhs => rw [he]
    rw [(U p).map_update_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(U p).map_update_smul,comp_update]
  have hl : length hg U p = arrayNorm fun q => ‖D q‖ := by
    rw [length_array hg hb]
    exact (arrayNorm_reindex e fun K : Fin i → Fin 3 => ‖U p (b ∘ K)‖).symm
  have hS : arrayNorm (fun q => |S q|) = arrayNorm S := by simp only [arrayNorm,sq_abs]
  rw [← arrayNorm_reindex e,hl]
  change _ ≤ arrayNorm S * _
  rw [← hS]
  refine le_trans (arrayNorm_mono (fun _ => norm_nonneg _) fun q => ?_)
    (arrayNorm_contract (fun q => |S q|) fun q => ‖D q‖)
  obtain ⟨a,r⟩ := q
  change ‖U p (update (b ∘ e (a,r)) m (L (b (e (a,r) m))))‖ ≤ _
  rw [hv,hm]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,hu]

end Slots

/-- The array of a field on the vectors of a frame. -/
def frameSlots (E : Fin 3 → X) (U : Field X V i) (x : X) : Slots i V :=
  WithLp.toLp 2 fun K => U x fun k => E (K k)

section Substitution

/-- One entry of an array, put in another place. -/
def slotUnit (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K L : Fin i → Fin 3) : Slots i V →L[ℝ] Slots i V :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin i → Fin 3 => V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin i → Fin 3 => V) K)).comp
      (PiLp.proj 2 (fun _ : Fin i → Fin 3 => V) L)

/-- The action of a coefficient matrix on all slots. -/
def slotAction (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (i : ℕ) (A : Mat₃) :
    Slots i V →L[ℝ] Slots i V :=
  ∑ K : Fin i → Fin 3, ∑ L : Fin i → Fin 3, (∏ k, A (L k) (K k)) • slotUnit V K L

theorem slotAction_apply (A : Mat₃) (a : Slots i V) (K : Fin i → Fin 3) :
    slotAction V i A a K = ∑ L : Fin i → Fin 3, (∏ k, A (L k) (K k)) • a L := by
  rw [slotAction,_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single K]
  · rw [_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    change (∏ k, A (L k) (K k)) • Pi.single (M := fun _ : Fin i → Fin 3 => V) K (a L) K = _
    rw [Pi.single_eq_same]
  · intro K' _ hK
    rw [_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    refine Finset.sum_eq_zero fun L _ => ?_
    change (∏ k, A (L k) (K' k)) • Pi.single (M := fun _ : Fin i → Fin 3 => V) K' (a L) K = _
    rw [Pi.single_eq_of_ne hK.symm,smul_zero]
  · exact fun h => absurd (Finset.mem_univ K) h

theorem slotAction_smooth : ContDiff ℝ ∞ (slotAction V i) := by
  refine ContDiff.sum fun K _ => ContDiff.sum fun L _ => ?_
  have hp : ContDiff ℝ ∞ fun A : Mat₃ => ∏ k, A (L k) (K k) := contDiff_prod fun k _ =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ (L k) (K k))).contDiff
  haveI : IsBoundedSMul ℝ (Slots i V →L[ℝ] Slots i V) :=
    @NormedSpace.toIsBoundedSMul ℝ (Slots i V →L[ℝ] Slots i V) _ _ _
  exact hp.smul contDiff_const

theorem slotAction_frame (E : Fin 3 → X) (U : Field X V i) (x : X) :
    slotAction V i (frameArray E) (slotArray U x) = frameSlots E U x := by
  refine PiLp.ext fun K => ?_
  rw [slotAction_apply]
  exact (field_sum U x fun k => E (K k)).symm

end Substitution

namespace BufferData

variable {s b c l C_S H t : ℝ} {B : BufferData s b c l C_S H} {E : Fin 3 → Event → X}

/-- In the frame the square sum is the length for the current metric. -/
theorem IsFrame.norm_slots (h : IsFrame B E) (ht : t ∈ Icc s b) (U : Field X V i) (x : X) :
    ‖frameSlots (fun k => E k (t,x)) U x‖ =
      length (Leaf.riemannian B.space (B.time ht)) U x := by
  have hF := h.frame t ht
  rw [length_array _ (hF.ortho x),PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun K _ => ?_)
  refine congrArg (fun v => ‖U x v‖ ^ 2) (funext fun k => ?_)
  exact (hF.basis_apply x (K k)).symm

/-- The equation `Ė = BE` for a Fermi frame. -/
theorem IsFrame.derivative (h : IsFrame B E) (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i)))
    (ht : t ∈ Icc s b) (k : Fin 3) (x : X) : HasDerivWithinAt (fun u => E k (u,x))
      (Leaf.B B.space (B.time ht) x (E k (t,x))) (Icc s b) t :=
  (IsFermi.derivative (E₀ := fun k x => E k (s,x)) ⟨h.smooth,fun _ _ => rfl,fun _ => hE⟩ h.lt ht k
    x).mono B.subset

/-- The derivative of the array of a field in a Fermi frame. -/
def slotsDot (B : BufferData s b c l C_S H) (E : Fin 3 → Event → X) (ht : t ∈ Icc s b)
    (Q : ℝ → Field X V i) (x : X) : Slots i V :=
  frameSlots (fun k => E k (t,x)) (dot (Icc s b) Q t) x + ∑ m : Fin i, WithLp.toLp 2 fun K =>
    Q t x (update (fun k => E (K k) (t,x)) m (Leaf.B B.space (B.time ht) x (E (K m) (t,x))))

theorem IsFrame.slots_derivative (h : IsFrame B E)
    (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i))) {Q : ℝ → Field X V i}
    (hQ : SmoothFields (Icc s b) Q) (ht : t ∈ Icc s b) (x : X) :
    HasDerivWithinAt (fun u => frameSlots (fun k => E k (u,x)) (Q u) x) (slotsDot B E ht Q x)
      (Icc s b) t := by
  have hp : HasDerivWithinAt (fun u K => Q u x fun k => E (K k) (u,x)) (fun K : Fin i → Fin 3 =>
      dot (Icc s b) Q t x (fun k => E (K k) (t,x)) + ∑ m, Q t x (update (fun k => E (K k) (t,x)) m
        (Leaf.B B.space (B.time ht) x (E (K m) (t,x))))) (Icc s b) t :=
    hasDerivWithinAt_pi.mpr fun K => hQ.moving ht fun m => h.derivative hE ht (K m) x
  have hd := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin i → Fin 3 =>
    V).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hp
  refine hd.congr_deriv (PiLp.ext fun K => ?_)
  change _ = (slotsDot B E ht Q x) K
  rw [slotsDot,PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply]
  rfl

/-- Every slot costs at most `|k|`. -/
theorem IsFrame.slot_bound (h : IsFrame B E) (ht : t ∈ Icc s b) (U : Field X V i) (m : Fin i)
    (x : X) : ‖(WithLp.toLp 2 fun K : Fin i → Fin 3 => U x (update (fun k => E (K k) (t,x)) m
        (Leaf.B B.space (B.time ht) x (E (K m) (t,x)))) : Slots i V)‖ ≤
      length (Leaf.riemannian B.space (B.time ht)) (Leaf.k B.space (B.time ht)) x *
        length (Leaf.riemannian B.space (B.time ht)) U x := by
  let r := B.time ht
  let hg := Leaf.riemannian B.space r
  have hF := h.frame t ht
  have hb := hF.ortho x
  have hv (k : Fin 3) : hF.basis x k = E k (t,x) := hF.basis_apply x k
  have hl := arrayNorm_slot hg hb U m fun v => Leaf.B B.space r x v
  have hn₀ : 0 < B.space.n (t,x) := B.space.n_pos (Leaf.slab_mem B.space r x)
  have hn₁ : B.space.n (t,x) ≤ 1 := (B.lapse t ht x).2
  have hk : arrayNorm (fun q : Fin 3 × Fin 3 => Leaf.metric B.space r x
      (Leaf.B B.space r x (hF.basis x q.1)) (hF.basis x q.2)) ≤
        length hg (Leaf.k B.space r) x := by
    rw [array_two hg hb]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => ?_)
    have hp : Leaf.metric B.space r x (Leaf.B B.space r x (hF.basis x q.1)) (hF.basis x q.2) =
        B.space.n (t,x) * Leaf.second B.space r x (hF.basis x q.1) (hF.basis x q.2) :=
      Leaf.B_pair B.space r x _ _
    refine (congrArg (· ^ 2) hp).trans_le ?_
    change (B.space.n (t,x) * _) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hn₀.le hn₁)
  refine le_trans (le_of_eq ?_) (hl.trans (mul_le_mul_of_nonneg_right hk (length_nonneg hg U x)))
  rw [PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun K _ => ?_)
  refine congrArg (fun v => ‖U x v‖ ^ 2) ?_
  change update (fun k => E (K k) (t,x)) m _ = update (hF.basis x ∘ K) m
    (Leaf.B B.space r x (hF.basis x (K m)))
  rw [hv,show hF.basis x ∘ K = fun k => E (K k) (t,x) from funext fun k => hv (K k)]
  rfl

/-- **Lemma** `st:fd042-1:fixed-energy`. For a smooth orthonormal Fermi frame with coefficients in
`C¹(J;C_b⁰)` and a smooth field of rank `i` with coordinate array in `C¹(J;L²(dx))`, the array of
the field in the frame is a path of class `C¹` in the space `L²` of the initial leaf measure. Its
norm is the current leaf norm, and each slot costs H in the bound for the derivative. -/
theorem IsFrame.fixed_energy [FiniteDimensional ℝ V] (h : IsFrame B E)
    (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i)))
    (hM : BoundedPath s b 1 0 fun t x => frameArray fun k => E k (t,x)) {Q : ℝ → Field X V i}
    (hQ : SmoothFields (Icc s b) Q) (hP : SobolevPath s b 1 0 fun t => slotArray (Q t)) :
    ∃ q : ℝ → Lp (Slots i V) 2 (volumeMeasure
        (Leaf.riemannian B.space (B.time (left_mem_Icc.mpr B.le)))),
      ContDiffOn ℝ 1 q (Icc s b) ∧ ∀ (t : ℝ) (ht : t ∈ Icc s b),
        q t =ᵐ[volumeMeasure (Leaf.riemannian B.space (B.time (left_mem_Icc.mpr B.le)))]
          (fun x => frameSlots (fun k => E k (t,x)) (Q t) x) ∧
        B.leafNorm ht 2 (Q t) < ⊤ ∧ B.leafNorm ht 2 (dot (Icc s b) Q t) < ⊤ ∧
        ‖q t‖ = (B.leafNorm ht 2 (Q t)).toReal ∧
        ‖derivWithin q (Icc s b) t‖ ≤ (B.leafNorm ht 2 (dot (Icc s b) Q t)).toReal +
          i * H * (B.leafNorm ht 2 (Q t)).toReal := by
  let r₀ := B.time (left_mem_Icc.mpr B.le)
  let μ := volumeMeasure (Leaf.riemannian B.space r₀)
  have hμ (t : ℝ) (ht : t ∈ Icc s b) :
      volumeMeasure (Leaf.riemannian B.space (B.time ht)) = μ :=
    (B.volume_eq ht).trans (B.volume_eq (left_mem_Icc.mpr B.le)).symm
  have hμ₀ : μ ≤ ENNReal.ofReal (l ^ (3/2:ℝ)) • volume := by
    obtain ⟨-,-,-,-,-,hd⟩ := ComparableCoordinates.metric_comparison.{0}
      (Leaf.riemannian B.space r₀) B.one_le (B.comparable s (left_mem_Icc.mpr B.le))
    have hv := B.volume_eq (left_mem_Icc.mpr B.le)
    refine hv.trans_le ?_
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hd x).2)
  obtain ⟨F,hF,hFe⟩ := SobolevPath.apply₂ (ContinuousLinearMap.id ℝ (Slots i V →L[ℝ] Slots i V))
    (hM.comp (slotAction_smooth (V := V) (i := i))) hP
  rw [Connection.Buffer.Path,if_neg h.lt.ne] at hF
  let T : Connection.Buffer.H 0 (Slots i V) →L[ℝ] Lp (Slots i V) 2 μ :=
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ₀).comp (Connection.Buffer.H.value 0)
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hμ₀
  have hq (t : ℝ) (ht : t ∈ Icc s b) :
      T (F t) =ᵐ[μ] fun x => frameSlots (fun k => E k (t,x)) (Q t) x := by
    refine (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ₀
      (Connection.Buffer.H.value 0 (F t))).trans (hac.ae_eq ((hFe t ht).trans ?_))
    exact .of_forall fun x => slotAction_frame (fun k => E k (t,x)) (Q t) x
  have hc : ContDiffOn ℝ 1 (fun t => T (F t)) (Icc s b) := T.contDiff.comp_contDiffOn hF
  have hu := uniqueDiffOn_Icc h.lt
  refine ⟨fun t => T (F t),hc,fun t ht => ?_⟩
  let hg := Leaf.riemannian B.space (B.time ht)
  let κ := length hg (Leaf.k B.space (B.time ht))
  let D : Lp (Slots i V) 2 μ := derivWithin (fun t => T (F t)) (Icc s b) t
  have hd : D =ᵐ[μ] slotsDot B E ht Q :=
    Window.class_derivative (hu t ht) ht
      ((hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt) hq
      (.of_forall fun x => h.slots_derivative hE hQ ht x)
  have hκ : ∀ᵐ x ∂μ, κ x ≤ H := by
    have hb := (Leaf.le_bounds B.space (B.time ht)).2.1.1.trans (B.bound t ht)
    rw [hμ t ht,eLpNorm_exponent_top] at hb
    filter_upwards [ae_le_eLpNormEssSup (f := κ) (μ := μ)] with x hx
    have hx' := hx.trans hb
    rw [Real.enorm_of_nonneg (length_nonneg hg _ x)] at hx'
    exact (ENNReal.ofReal_le_ofReal_iff B.H_nonneg).mp hx'
  have hs : ∀ᵐ x ∂μ, ‖∑ m : Fin i, (WithLp.toLp 2 fun K : Fin i → Fin 3 => Q t x (update
      (fun k => E (K k) (t,x)) m (Leaf.B B.space (B.time ht) x (E (K m) (t,x)))) : Slots i V)‖ ≤
        i * H * length hg (Q t) x := by
    filter_upwards [hκ] with x hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => (h.slot_bound ht (Q t) m
      x).trans (mul_le_mul_of_nonneg_right hx (length_nonneg hg _ x))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  have hH := B.H_nonneg
  have hN : ‖T (F t)‖ₑ = B.leafNorm ht 2 (Q t) := by
    rw [Lp.enorm_def,eLpNorm_congr_ae (hq t ht),leafNorm,hμ t ht,← eLpNorm_norm]
    exact congrArg (eLpNorm · 2 μ) (funext fun x => h.norm_slots ht (Q t) x)
  have hN₀ : B.leafNorm ht 2 (Q t) < ⊤ := hN ▸ enorm_lt_top
  have m₀ : AEStronglyMeasurable (length hg (Q t)) μ :=
    ((hQ.slice ht).length_continuous hg).aestronglyMeasurable
  have hQd : Smooth (dot (Icc s b) Q t) := by
    have hQ' := hQ
    rw [← B.full h.lt] at hQ' ⊢
    exact hQ'.dot_smooth.slice (B.subset ht)
  have m₁ : AEStronglyMeasurable (length hg (dot (Icc s b) Q t)) μ :=
    (hQd.length_continuous hg).aestronglyMeasurable
  have hi : (0:ℝ) ≤ i * H := mul_nonneg (Nat.cast_nonneg i) hH
  have e₀ : eLpNorm (length hg (Q t)) 2 μ = B.leafNorm ht 2 (Q t) := by rw [leafNorm,hμ t ht]
  have e₁ : eLpNorm (length hg (dot (Icc s b) Q t)) 2 μ =
      B.leafNorm ht 2 (dot (Icc s b) Q t) := by rw [leafNorm,hμ t ht]
  have hW := Lp.eLpNorm_lt_top D
  have hN₁ : B.leafNorm ht 2 (dot (Icc s b) Q t) < ⊤ := by
    rw [← e₁]
    refine (eLpNorm_mono_ae (g := fun x => ‖D x‖ + i * H * length hg (Q t) x) ?_).trans_lt
      ((eLpNorm_sum (Lp.aestronglyMeasurable D).norm (m₀.const_mul _) (eLpNorm_norm D).le
        (eLpNorm_scale hi e₀.le)).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hW,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN₀⟩))
    filter_upwards [hd,hs] with x h₁ h₂
    have h₃ : frameSlots (fun k => E k (t,x)) (dot (Icc s b) Q t) x =
        D x - ∑ m : Fin i, WithLp.toLp 2 fun K =>
          Q t x (update (fun k => E (K k) (t,x)) m
            (Leaf.B B.space (B.time ht) x (E (K m) (t,x)))) := by
      rw [h₁]
      exact (add_sub_cancel_right _ _).symm
    rw [Real.norm_of_nonneg (length_nonneg hg _ x),Real.norm_of_nonneg (by
      have := length_nonneg hg (Q t) x
      positivity),← h.norm_slots ht,h₃]
    exact (norm_sub_le _ _).trans (add_le_add_right h₂ _)
  refine ⟨hq t ht,hN₀,hN₁,?_,?_⟩
  · rw [← hN,toReal_enorm]
  · have h₁ : eLpNorm D 2 μ ≤
        B.leafNorm ht 2 (dot (Icc s b) Q t) + ENNReal.ofReal (i * H) * B.leafNorm ht 2 (Q t) := by
      refine (eLpNorm_mono_ae (g := fun x => length hg (dot (Icc s b) Q t) x +
        i * H * length hg (Q t) x) ?_).trans (eLpNorm_sum m₁ (m₀.const_mul _) e₁.le
          (eLpNorm_scale hi e₀.le))
      filter_upwards [hd,hs] with x h₁ h₂
      have h₀ := length_nonneg hg (Q t) x
      have h₀' := length_nonneg hg (dot (Icc s b) Q t) x
      rw [h₁,Real.norm_of_nonneg (by positivity),slotsDot,← h.norm_slots ht (dot (Icc s b) Q t)]
      exact (norm_add_le _ _).trans (add_le_add_right h₂ _)
    change ‖D‖ ≤ _
    rw [Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hN₁.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN₀.ne⟩) h₁).trans_eq ?_
    rw [ENNReal.toReal_add hN₁.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN₀.ne),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hi]

end BufferData
end Curvature.Coulomb
