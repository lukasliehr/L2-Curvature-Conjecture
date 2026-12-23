import Curvature.Strategy.Bootstrap.Label
import Curvature.Strategy.Norms

/-!
# The scalar dual norm

For (B9) and (B10) of `st:strategyoftheproof:bootstrap`. An array of functions on a leaf is
tested against compact smooth real arrays on the whole leaf with `‖dΨ‖₂ ≤ 1`. For smooth
arrays on the slab the extended norm is lower semicontinuous in time: in the labels of the
normal product the tests are the same at all times, and for a fixed test the pairing and the
size of the differential are continuous. The same supremum is obtained from the tests with
`‖dΨ‖₂ < 1`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {ι : Type*}

/-- Compact smooth real test arrays on a whole leaf. -/
def LeafTest (s : S.J) (Ψ : ι → S.Leaf s → ℝ) : Prop :=
  ∀ a, ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (Ψ a) ∧ HasCompactSupport (Ψ a)

/-- The pairing of an array with a test array. -/
def testPairing [Fintype ι] (Z : ι → S.M → ℝ) (s : S.J) (Ψ : ι → S.Leaf s → ℝ) : ℝ :=
  ∫ z, ∑ a, Z a z.val * Ψ a z ∂S.μ s

/-- The square `‖dΨ‖₂²` for the metric of the leaf. -/
def testEnergy [Fintype ι] (s : S.J) (Ψ : ι → S.Leaf s → ℝ) : ℝ :=
  ∑ a, ∫ z, Green.covectorLength (S.h s) (mvfderiv S₃ (Ψ a)) z ^ 2 ∂S.μ s

/-- The norm `‖Z(s)‖_{*,s}`. -/
def dual [Fintype ι] (Z : ι → S.M → ℝ) (s : S.J) : ℝ≥0∞ :=
  ⨆ (Ψ : ι → S.Leaf s → ℝ) (_ : S.LeafTest s Ψ) (_ : S.testEnergy s Ψ ≤ 1),
    ENNReal.ofReal |S.testPairing Z s Ψ|

/-- A test array in the initial labels, seen on the leaf at time `s`. -/
def carry (s : S.J) (ψ : ι → S.Leaf S.zero → ℝ) : ι → S.Leaf s → ℝ :=
  fun a z => ψ a (S.site z.val)

theorem carry_eq (s : S.J) (ψ : ι → S.Leaf S.zero → ℝ) (a : ι) :
    S.carry s ψ a = ψ a ∘ (S.flow s).symm := funext fun z => congrArg (ψ a) (S.site_leaf s z)

theorem carry_test {s : S.J} {ψ : ι → S.Leaf S.zero → ℝ} :
    S.LeafTest s (S.carry s ψ) ↔ S.LeafTest S.zero ψ := by
  refine forall_congr' fun a => ?_
  rw [carry_eq]
  refine and_congr ⟨fun h => ?_,fun h => h.comp (S.flow s).symm.contMDiff⟩ ⟨fun h => ?_,fun h =>
    h.comp_homeomorph (S.flow s).symm.toHomeomorph⟩
  · have hc := h.comp (S.flow s).contMDiff
    exact hc.congr fun z => congrArg (ψ a) ((S.flow s).symm_apply_apply z).symm
  · have hc := h.comp_homeomorph (S.flow s).toHomeomorph
    refine (congrArg HasCompactSupport (funext fun z => ?_)).mp hc
    exact congrArg (ψ a) ((S.flow s).symm_apply_apply z)

theorem carry_surjective (s : S.J) (Ψ : ι → S.Leaf s → ℝ) : ∃ ψ, S.carry s ψ = Ψ :=
  ⟨fun a => Ψ a ∘ S.flow s,funext fun a => by
    rw [carry_eq]
    exact funext fun z => congrArg (Ψ a) ((S.flow s).apply_symm_apply z)⟩

/-- Integrals over a leaf in the initial labels. -/
theorem integral_labels (s : S.J) (F : S.M → ℝ) :
    ∫ z, F z.val ∂S.μ s = ∫ z, F (S.X (s,z)) ∂S.μ S.zero := by
  rw [← (S.flow_volume s).map_eq]
  exact (S.flow s).toHomeomorph.measurableEmbedding.integral_map (fun z : S.Leaf s => F z.val)

/-- Leaf integrals of a continuous function supported over a compact set of labels are
continuous in time, including the two end times. -/
theorem integral_continuous {F : S.M → ℝ} (hF : Continuous F) {K : Set (S.Leaf S.zero)}
    (hK : IsCompact K) (h₀ : ∀ p, S.site p ∉ K → F p = 0) :
    Continuous fun s : S.J => ∫ z, F (S.X (s,z)) ∂S.μ S.zero := by
  have hG : Continuous (Function.uncurry fun (s : S.J) (z : S.Leaf S.zero) => F (S.X (s,z))) :=
    hF.comp S.home.continuous
  haveI : CompactSpace S.J := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (continuous_parametric_integral_of_continuous (μ := S.μ S.zero) hG hK).congr fun s => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
    h₀ _ (by rwa [S.site_X])

/-- Derivatives vanish off the support. -/
theorem d_off {φ : S.M → ℝ} {p : S.M} (h : p ∉ tsupport φ) (μ : Fin 4) : S.d μ φ p = 0 := by
  have he : φ =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hd : mvfderiv A₄ φ p = mvfderiv A₄ (fun _ : S.M => (0:ℝ)) p := he.mfderiv_eq
  rw [d_apply,hd,mvfderiv_const]
  rfl

theorem site_continuous : Continuous S.site :=
  continuous_snd.comp (S.maximal.parametrization S.zero).homeo.symm.continuous

theorem site_support {ψ : S.Leaf S.zero → ℝ} {p : S.M} (h : S.site p ∉ tsupport ψ) :
    p ∉ tsupport (ψ ∘ S.site) := fun hp =>
  h (tsupport_comp_subset_preimage ψ S.site_continuous hp)

section Finite

variable [Fintype ι] {Z : ι → S.M → ℝ} {ψ : ι → S.Leaf S.zero → ℝ}

theorem pairing_labels (Z : ι → S.M → ℝ) (ψ : ι → S.Leaf S.zero → ℝ) (s : S.J) :
    S.testPairing Z s (S.carry s ψ) =
      ∫ z, (fun p => ∑ a, Z a p * ψ a (S.site p)) (S.X (s,z)) ∂S.μ S.zero :=
  S.integral_labels s fun p => ∑ a, Z a p * ψ a (S.site p)

theorem energy_labels (hψ : S.LeafTest S.zero ψ) (s : S.J) :
    S.testEnergy s (S.carry s ψ) = ∑ a, ∫ z, (fun p =>
      S.len (S.grad fun _ : Unit => ψ a ∘ S.site) p ^ 2) (S.X (s,z)) ∂S.μ S.zero := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    (S.integral_labels s fun p => S.len (S.grad fun _ : Unit => ψ a ∘ S.site) p ^ 2)
  exact congrArg (· ^ 2) (S.leaf_length (S.site_smooth (hψ a).1).mdifferentiable s z)

/-- For a fixed test in the labels the pairing is continuous in time. -/
theorem pairing_continuous (hZ : ∀ a, Continuous (Z a)) (hψ : S.LeafTest S.zero ψ) :
    Continuous fun s : S.J => S.testPairing Z s (S.carry s ψ) := by
  simp only [S.pairing_labels]
  refine S.integral_continuous (F := fun p => ∑ a, Z a p * ψ a (S.site p))
    (continuous_finsetSum _ fun a _ => (hZ a).mul ((hψ a).1.continuous.comp S.site_continuous))
    (isCompact_iUnion fun a => (hψ a).2) fun p hp => Finset.sum_eq_zero fun a _ => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hp (mem_iUnion.mpr ⟨a,h⟩),mul_zero]

/-- For a fixed test in the labels the size of its differential is continuous in time. -/
theorem energy_continuous (hψ : S.LeafTest S.zero ψ) :
    Continuous fun s : S.J => S.testEnergy s (S.carry s ψ) := by
  simp only [S.energy_labels hψ]
  refine continuous_finsetSum _ fun a _ => S.integral_continuous
    (F := fun p => S.len (S.grad fun _ : Unit => ψ a ∘ S.site) p ^ 2) ?_ (hψ a).2 fun p hp => ?_
  · exact (S.len_continuous fun b =>
      (grad_smooth (fun _ => S.site_smooth (hψ a).1) b).mdifferentiable.continuous).pow 2
  · rw [S.len_sq]
    exact Finset.sum_eq_zero fun b _ => by
      rw [grad,S.d_off (S.site_support hp),zero_pow two_ne_zero]

/-- Scaling a test array. -/
theorem testEnergy_smul {s : S.J} {Ψ : ι → S.Leaf s → ℝ} (h : S.LeafTest s Ψ) (c : ℝ) :
    S.testEnergy s (fun a z => c * Ψ a z) = c ^ 2 * S.testEnergy s Ψ := by
  rw [testEnergy,testEnergy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hd : mvfderiv S₃ (fun z => c * Ψ a z) z = c • mvfderiv S₃ (Ψ a) z := by
    have hc := mvfderiv_mul (I := S₃) (mdifferentiableAt_const (c := c) (x := z))
      ((h a).1.mdifferentiable (by simp) z)
    rw [mvfderiv_const,smul_zero,add_zero] at hc
    exact hc
  have hs (q : Green.Covector (S.Leaf s)) : Green.covectorLength (S.h s) q z ^ 2 =
      Green.pair (S.h s) q q z := Green.covectorLength_sq (S.riemannian s) q z
  change Green.covectorLength (S.h s) (mvfderiv S₃ fun z => c * Ψ a z) z ^ 2 =
    c ^ 2 * Green.covectorLength (S.h s) (mvfderiv S₃ (Ψ a)) z ^ 2
  rw [hs,hs,Green.pair,Green.pair,hd,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem testPairing_smul (Z : ι → S.M → ℝ) (s : S.J) (Ψ : ι → S.Leaf s → ℝ) (c : ℝ) :
    S.testPairing Z s (fun a z => c * Ψ a z) = c * S.testPairing Z s Ψ := by
  rw [testPairing,testPairing,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ∑ a, Z a z.val * (c * Ψ a z) = c * ∑ a, Z a z.val * Ψ a z
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

omit [Fintype ι] in
theorem LeafTest.smul {S : Slab.{u}} {s : S.J} {Ψ : ι → S.Leaf s → ℝ} (h : S.LeafTest s Ψ) (c : ℝ) :
    S.LeafTest s fun a z => c * Ψ a z :=
  fun a => ⟨contMDiff_const.mul (h a).1,(h a).2.mul_left⟩

/-- The tests with `‖dΨ‖₂ < 1` give the same supremum. -/
theorem dual_strict (Z : ι → S.M → ℝ) (s : S.J) :
    S.dual Z s = ⨆ (Ψ : ι → S.Leaf s → ℝ) (_ : S.LeafTest s Ψ) (_ : S.testEnergy s Ψ < 1),
      ENNReal.ofReal |S.testPairing Z s Ψ| := by
  refine le_antisymm ?_ (iSup_mono fun Ψ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.le,le_rfl⟩)
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun hE => ?_
  have hc : Tendsto (fun c : ℝ => ENNReal.ofReal |c * S.testPairing Z s Ψ|) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal |S.testPairing Z s Ψ|)) := by
    have h : Continuous fun c : ℝ => ENNReal.ofReal |c * S.testPairing Z s Ψ| :=
      ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const).abs
    have h₁ := h.tendsto 1
    rw [one_mul] at h₁
    exact h₁.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
  refine le_iSup_of_le (fun a z => c * Ψ a z) (le_iSup_of_le (hΨ.smul c) (le_iSup_of_le ?_ ?_))
  · rw [S.testEnergy_smul hΨ]
    have h₂ : c ^ 2 < 1 := pow_lt_one₀ hc.1.le hc.2 two_ne_zero
    exact (mul_le_of_le_one_right (sq_nonneg c) hE).trans_lt h₂
  · rw [S.testPairing_smul]

/-- For arrays that are continuous on the slab the extended norm is lower semicontinuous in
time, up to both end times. -/
theorem dual_lowerSemicontinuous (hZ : ∀ a, Continuous (Z a)) : LowerSemicontinuous (S.dual Z) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have he : S.dual Z ⁻¹' Ioi c = ⋃ (ψ : ι → S.Leaf S.zero → ℝ) (_ : S.LeafTest S.zero ψ),
      {s | S.testEnergy s (S.carry s ψ) < 1} ∩
        {s | c < ENNReal.ofReal |S.testPairing Z s (S.carry s ψ)|} := by
    ext s
    rw [mem_preimage,mem_Ioi,S.dual_strict]
    simp only [lt_iSup_iff,mem_iUnion,mem_inter_iff,mem_setOf_eq,exists_prop]
    constructor
    · rintro ⟨Ψ,hΨ,hE,hc⟩
      obtain ⟨ψ,rfl⟩ := S.carry_surjective s Ψ
      exact ⟨ψ,(S.carry_test).mp hΨ,hE,hc⟩
    · rintro ⟨ψ,hψ,hE,hc⟩
      exact ⟨_,(S.carry_test).mpr hψ,hE,hc⟩
  rw [he]
  exact isOpen_iUnion fun ψ => isOpen_iUnion fun hψ =>
    (isOpen_lt (S.energy_continuous hψ) continuous_const).inter
      (isOpen_lt continuous_const
        (ENNReal.continuous_ofReal.comp (S.pairing_continuous hZ hψ).abs))

open Classical in
/-- The dual norm as a function of the real time, zero off the slab. -/
def dualAt (Z : ι → S.M → ℝ) (r : ℝ) : ℝ≥0∞ :=
  if h : r ∈ S.J.carrier then S.dual Z ⟨r,h⟩ else 0

theorem dualAt_eq (Z : ι → S.M → ℝ) (s : S.J) : S.dualAt Z s = S.dual Z s := dif_pos s.property

theorem dualAt_measurable (hZ : ∀ a, Continuous (Z a)) : Measurable (S.dualAt Z) := by
  have hm : Measurable fun s : S.J => S.dualAt Z s := by
    simp only [S.dualAt_eq]
    exact (S.dual_lowerSemicontinuous hZ).measurable
  refine measurable_of_restrict_of_restrict_compl (s := S.J.carrier) measurableSet_Icc hm ?_
  have h : (S.J.carrierᶜ).restrict (S.dualAt Z) = fun _ => 0 := funext fun r => dif_neg r.property
  rw [h]
  exact measurable_const

/-- The norm `‖Z‖_{2,*,s} = (∫_{(0,s)} ‖Z(t)‖²_{*,t} dt)^{1/2}`. -/
def dualNorm (Z : ι → S.M → ℝ) (s : ℝ) : ℝ≥0∞ :=
  eLpNorm (S.dualAt Z) 2 (volume.restrict (Ioo 0 s))

theorem dualNorm_zero (Z : ι → S.M → ℝ) : S.dualNorm Z 0 = 0 := by simp [dualNorm]

theorem dualNorm_sq (Z : ι → S.M → ℝ) (s : ℝ) :
    S.dualNorm Z s ^ 2 = ∫⁻ r in Ioo 0 s, S.dualAt Z r ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := S.dualAt Z) (μ := volume.restrict (Ioo 0 s))
    (p := 2) (by norm_num)
  simp only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat,enorm_eq_self] at h
  exact h

theorem dualNorm_mono (Z : ι → S.M → ℝ) {r s : ℝ} (h : r ≤ s) : S.dualNorm Z r ≤ S.dualNorm Z s :=
  eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl)

end Finite

end Curvature.Strategy.Slab
