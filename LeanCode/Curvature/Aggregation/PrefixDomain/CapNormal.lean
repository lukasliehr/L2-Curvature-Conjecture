import Curvature.Aggregation.PrefixDomain.CapScalar
import Curvature.TransportCap.Splitting

/-!
# The normal bounds of the individual caps

Lemma `st:fd147-3:domain`, the record of `st:fm144-2:normal-input` on an individual cap. The own
norms of `Lf_r` and `∇Lf_r` are those of the cut source estimates, and the full gradient has the
section bound of the prefix. The measure of the support of `χ₀` on a face is the integral in time of
its area on the sections. The caps of `Lf_r` in the slab have the loss `Λ^{5/12}` by the
decomposition `st:a17-transport-cap:decomposition` of the transport record, and the caps of `f_r`
at the two end times are among the slice norms of the cap record.
-/

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical
open Optical.NormalData (Event)
open PrefixData (CapRecord)
open TransportCap (Cap Localizer SliceFrame Transport rank)

/-- The number `D` bounds the caps of `Lf_r` for all transport records with the constants
`K,K_sh,A₀,C₀`. -/
def NullConstant (K Ksh A₀ C₀ D : ℝ) : Prop := ∀ {S : ℝ} (G : Transport S K) (b : Cap G)
  (m : Localizer Ksh) (X Y : Event → Sphere → Tensor Space 0 2), b.Physical m X Y A₀ C₀ →
    ∀ r k : ℕ, ∀ a ∈ Icc (-2:ℤ) 1, ∀ e : SliceFrame G.slab,
      eLpNorm (b.signed e a k fun q θ => G.along (fun q => G.symbol m r q θ) q θ) 2 G.V ≤
        ENNReal.ofReal (rank (max K A₀) D b.c k * b.Λ ^ (5/12 : ℝ) * (m.ε * (1/64) ^ r) * b.γ)

/-- Such a number exists. It is chosen after `K,K_sh,A₀,C₀`. -/
theorem exists_nullConstant (K Ksh A₀ C₀ : ℝ) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) :
    ∃ D : ℝ, 1 ≤ D ∧ NullConstant K Ksh A₀ C₀ D := by
  obtain ⟨D,hD,H⟩ := Cap.transport_split K Ksh A₀ C₀ hA₀ hC₀ {0}
  refine ⟨D,hD,fun {S} G b m X Y h r k a ha e => ?_⟩
  have h₀ : (fun q θ => G.along (fun q => G.symbol m r q θ) q θ) ∈ G.derived m 0 r :=
    .inr (.inl (funext fun q => funext fun θ => by rw [Real.rpow_zero,one_mul]))
  obtain ⟨F₁,F₂,-,-,-,h₁⟩ := H G b m X Y h.first h.split 0 (Finset.mem_singleton_self _) r k a ha e
    (h.rays.bare e a ha k) (h.rays.trace e a ha k) _ h₀
  exact (h₁ e).2.2.2.2

namespace CapChoice

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {Z : SignedPrefix C S η}
    {s : CapChoice Z} {K Ksh lo hi : ℝ} {I : Z.LabelInterval lo hi} {h₁ : 1 ≤ Ksh}
    {hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh} {hK : Z.ComparedAt K} {h₀ : 1 ≤ K} {hc : s.Chord K}
    {Xo Yo : Event → Sphere → Tensor Space 0 2} {Ca A₀ C₀ a : ℝ}

/-- The measure `dt dA_t` of the support of `χ₀` on a face is at most the area bound. -/
theorem _root_.Curvature.Aggregation.SignedPrefix.Supplied.support_le (hZ : Z.Supplied a) (v : ℝ)
    (θ : Sphere) : ∫⁻ q, {q : Event | q.2 ∈ tsupport C.χ₀}.indicator 1 q ∂Z.faceMeasure v θ ≤
      ENNReal.ofReal a := by
  have hs : MeasurableSet {q : Event | q.2 ∈ tsupport C.χ₀} :=
    measurable_snd (isClosed_tsupport C.χ₀).measurableSet
  rw [PhaseSlab.lintegral_face Z.phase (measurable_one.indicator hs) v θ]
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 S) : ∫⁻ x, {q : Event | q.2 ∈ tsupport C.χ₀}.indicator 1 (t,x)
      ∂Z.area t v θ ≤ ENNReal.ofReal a := by
    refine le_trans (le_of_eq ?_) (hZ.area t ht θ v)
    exact lintegral_indicator_one (isClosed_tsupport C.χ₀).measurableSet
  refine (setLIntegral_mono' measurableSet_Icc h₂).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero]
  refine mul_le_of_le_one_right zero_le ?_
  exact ENNReal.ofReal_le_one.mpr Z.datum.le_one

variable (H : CapRecord (s.transportCap hK hc) (Z.localizerAt h₁ hχ) Xo Yo Ca A₀ C₀)
    (hZ : Z.Supplied a)
include H hZ

/-- The bounds of `st:fm144-2:normal-input` with the base `A₁` and the constants `B`, `K_b`. -/
theorem normal_bounds {D A₁ B Kb : ℝ} (hD : NullConstant K Ksh A₀ C₀ D) (hA : max K A₀ ≤ A₁)
    (hC₀ : 0 ≤ √K * Ca) (hB : 4 * max 1 (√K * Ca) ≤ B) (hDB : D ≤ B) (hD₀ : 0 ≤ D)
    (ha : 2 * a ≤ Kb) : (s.chordCap h₀ hc).NormalBounds (I.symbol s.r) A₁ B Kb := by
  have he := (Z.e_pos s.r).le
  have ha₀ : 0 ≤ a := zero_le_one.trans hZ.one_le
  have hk₁ : 1 ≤ Kb := by linarith [hZ.one_le]
  have hA₁ : 1 ≤ A₁ := h₀.trans ((le_max_left _ _).trans hA)
  have hB₁ : 0 ≤ B := hD₀.trans hDB
  have hγ : 0 ≤ (s.chordCap h₀ hc).γ := (s.chordCap h₀ hc).datum.γ_nonneg
  have hi {i : ℤ} (hi : i ∈ Icc (0:ℤ) 1) : -i ∈ Icc (-2:ℤ) 1 :=
    ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have hr (k : ℕ) : 0 ≤ rank A₁ B s.annular.c k := rank_pos hA₁ hB₁ k
  refine ⟨?_,fun t ht v θ _ => ?_,fun v θ _ => ?_,fun e i h₂ k => ?_,fun e i h₂ k t ht => ?_⟩
  · have h₂ : Z.charted.own (s.chordCap h₀ hc).cap 2 (fun q θ => Z.symbolRate s.r q θ) ≤
        ENNReal.ofReal (a * Z.e s.r) := iSup₂_le fun θ _ => iSup_le fun v =>
      (le_self_add.trans le_self_add).trans (hZ.cut.source s.r v θ)
    have h₃ : Z.charted.own (s.chordCap h₀ hc).cap (3/2)
        (fun q θ => Z.opticalSlab.gradLength (fun q => Z.symbolRate s.r q θ) q) ≤
        ENNReal.ofReal (a * Z.e s.r) := iSup₂_le fun θ _ => iSup_le fun v =>
      le_add_self.trans (hZ.cut.source s.r v θ)
    refine (add_le_add h₂ h₃).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc a * Z.e s.r + a * Z.e s.r = 2 * a * Z.e s.r := by ring
      _ ≤ Kb * Z.e s.r := mul_le_mul_of_nonneg_right ha he
  · refine (hZ.gradient s.r θ v t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) he
  · exact (hZ.support_le v θ).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · refine (hD (Z.transportAt hK) (s.transportCap hK hc) (Z.localizerAt h₁ hχ) Xo Yo H.physical
      s.r k (-i) (hi h₂) e).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : 0 ≤ s.annular.Λ ^ (5/12 : ℝ) :=
      Real.rpow_nonneg (pow_nonneg zero_le_two _) _
    have h₃ : rank (max K A₀) D s.annular.c k ≤ rank A₁ B s.annular.c k := by
      have h₄ : 0 ≤ s.annular.c := s.annular.c_pos.le
      have h₅ : 0 ≤ max K A₀ := (zero_le_one.trans h₀).trans (le_max_left _ _)
      rw [rank,rank]
      gcongr
    have h₄ : rank A₁ B s.annular.c k ≤ Kb * rank A₁ B s.annular.c k :=
      le_mul_of_one_le_left (hr k) hk₁
    calc rank (max K A₀) D s.annular.c k * s.annular.Λ ^ (5/12 : ℝ) * Z.e s.r *
          (s.chordCap h₀ hc).γ = rank (max K A₀) D s.annular.c k *
            (s.annular.Λ ^ (5/12 : ℝ) * Z.e s.r * (s.chordCap h₀ hc).γ) := by ring
      _ ≤ Kb * rank A₁ B s.annular.c k *
            (s.annular.Λ ^ (5/12 : ℝ) * Z.e s.r * (s.chordCap h₀ hc).γ) :=
          mul_le_mul_of_nonneg_right (h₃.trans h₄) (by positivity)
      _ = Kb * rank A₁ B s.annular.c k * Z.e s.r * (s.chordCap h₀ hc).γ *
            s.annular.Λ ^ (5/12 : ℝ) := by ring
  · have ht' : t ∈ Icc 0 S := by
      rcases ht with rfl | rfl
      exacts [⟨le_rfl,Z.datum.pos.le⟩,⟨Z.datum.pos.le,le_rfl⟩]
    have h₃ := (weighted_le (I := I) (h₀ := h₀) H ((le_max_left _ _).trans hA) hC₀ hB (v := 0)
      ⟨by norm_num,by norm_num⟩ e (hi h₂) k).2.2 t ht'
    rw [(I.symbol s.r).weighted_zero] at h₃
    refine h₃.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₄ : rank A₁ B s.annular.c k ≤ Kb * rank A₁ B s.annular.c k :=
      le_mul_of_one_le_left (hr k) hk₁
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ he) hγ

end CapChoice
end Curvature.Aggregation
