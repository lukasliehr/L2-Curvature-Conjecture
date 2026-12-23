import Curvature.Measure.Coarea.SlabDivergence.Local

/-!
# The divergence formula on a slab with two caps

Step 4 of `st:coarea:slab-divergence`. The partition functions are smooth
on the compact slab. Near the support of the field their sum is one, so the
derivatives of the partition functions add up to zero.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold R ∞ N] {G : BilinearField R N} {K : Time.Domain} {τ : N → ℝ} {Q : K → Type*}
    [∀ s, TopologicalSpace (Q s)] [∀ s, ChartedSpace X (Q s)] [∀ s, IsManifold S ∞ (Q s)]
    {l : ∀ s, Q s → N} (h : TemporalSlab (V := X) R G K τ Q l)
    [∀ s, MeasurableSpace (Q s)] [∀ s, BorelSpace (Q s)] [∀ s, SecondCountableTopology (Q s)]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₀ : OrthonormalBasis ι ℝ TimeCut.Model) (b : OrthonormalBasis κ ℝ X)
    {V : ∀ p : N, TangentSpace R p} (hV : IsC1Field R V) [T2Space N]
    (hatlas : HasChartExtensions R R (id : N → N))
    (hface : ∀ s : K, s.val ∈ K.ends → ∀ x : Q s, ∃ χ, FaceChart τ (l s) s.val (l s x) χ)
    {bot top : K} (hbot : IsLeast K.carrier bot.val) (htop : IsGreatest K.carrier top.val)
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    {L : Set N} (hL : IsCompact L) (h₀ : ∀ p ∉ L, V p = 0)

include h hV h₀ hL hatlas hface hbot htop in
/-- The divergence formula on a slab with a lower and an upper cap. -/
theorem capped_divergence :
    Integrable (divergence h.metric.toSmoothMetric V)
      (h.metric.toSmoothMetric.volumeMeasure b₀) ∧
    (∀ s, Integrable (fun q => timeFlux R G τ V (l s q)) (h.sliceVolume b s)) ∧
    ∫ p, divergence h.metric.toSmoothMetric V p ∂h.metric.toSmoothMetric.volumeMeasure b₀ =
      (∫ q, timeFlux R G τ V (l top q) ∂h.sliceVolume b top) -
        ∫ q, timeFlux R G τ V (l bot q) ∂h.sliceVolume b bot := by
  have hg := h.metric.toSmoothMetric
  let F := timeFlux R G τ V
  have hF₀ (p) (hp : p ∉ L) : F p = 0 := by
    change _ * mvfderiv R τ p (V p) = 0
    rw [h₀ p hp,map_zero,mul_zero]
  have hF (s) : Integrable (fun q => F (l s q)) (h.sliceVolume b s) :=
    h.level_integrable b s hL (h.timeFlux_continuous hV) hF₀
  have hD₀ (p) (hp : p ∉ L) : divergence hg V p = 0 := divergence_zero b₀ hg hV hatlas
    ((hL.isClosed.isOpen_compl.eventually_mem hp).mono h₀)
  haveI := (hg.volumeMeasure_properties b₀).1
  have hD : Integrable (divergence hg V) (hg.volumeMeasure b₀) :=
    (divergence_continuous b₀ hg hV hatlas).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hL
        fun p hp => by_contra fun hn => hp (hD₀ p hn))
  refine ⟨hD,hF,?_⟩
  let O (a : N) : Set N := (extChartAt R a).source ∩ τ ⁻¹' ((K.carrier \ _root_.interior
    K.carrier) \ {τ a})ᶜ
  have hO (a) : IsOpen (O a) := (isOpen_extChartAt_source a).inter
    (((finite_endpoints K).sdiff.isClosed.isOpen_compl).preimage h.clock.continuous)
  have hcover : L ⊆ ⋃ a, O a := fun p _ => mem_iUnion.mpr
    ⟨p,mem_extChartAt_source p,fun hn => hn.2 rfl⟩
  obtain ⟨n,idx,ρ,-,-,hsupp,-,W,hW,hLW,hsum⟩ := finite_smooth_partition R hL O hO hcover
  have hρ (i) : ContMDiff R 𝓘(ℝ,ℝ) 1 (ρ i) := (ρ i).contMDiff.of_le (by simp)
  have hz (i) : ∀ p ∉ tsupport (ρ i), ρ i p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hends {r : ℝ} (hr : r ∈ K.ends) : r ∈ K.carrier \ _root_.interior K.carrier := by
    have hr' := (K.ends_iff r).mp hr
    have hm : r ∈ K.carrier := hr'.elim (·.1) (·.1)
    have hi := K.interior_iff ⟨r,hm⟩
    rw [K.mem_lowerEnd_iff,K.mem_upperEnd_iff,← not_or] at hi
    exact ⟨hm,fun h' => hi.mp h' hr'⟩
  have hloc (i) := h.local_divergence b₀ b hV (hρ i) (a := idx i) (hsupp i).1
    (fun p hp => ((hsupp i).2 hp).1) (hz i) hatlas hface hbot htop
      fun p hp he => by_contra fun hn =>
      ((hsupp i).2 hp).2 ⟨hends he,hn⟩
  have hint (i) := divergence_integrable b₀ hg hV hatlas (hρ i) (hsupp i).1 (hz i)
  have hint' (i) (s) : Integrable (fun q => ρ i (l s q) * F (l s q)) (h.sliceVolume b s) :=
    h.level_integrable b s (hsupp i).1 ((hρ i).continuous.mul (h.timeFlux_continuous hV))
      fun p hp => by rw [Pi.mul_apply,hz i p hp,zero_mul]
  have h₁ (p : N) : ∑ i, (ρ i p * divergence hg V p + mvfderiv R (ρ i) p (V p)) =
      divergence hg V p := by
    by_cases hp : p ∈ L
    · have hd : HasMFDerivAt R 𝓘(ℝ,ℝ) (∑ i, fun p => ρ i p) p
          (∑ i, mfderiv R 𝓘(ℝ,ℝ) (ρ i) p) :=
        HasMFDerivAt.sum fun i _ => ((hρ i).mdifferentiable one_ne_zero p).hasMFDerivAt
      have he : (∑ i, fun p => ρ i p) =ᶠ[𝓝 p] fun _ => 1 := by
        filter_upwards [hW.mem_nhds (hLW hp)] with q hq
        rw [Finset.sum_apply]
        exact hsum q hq
      have hd' := hd.mfderiv.symm.trans (he.mfderiv_eq.trans mfderiv_const)
      have hv : ∑ i, mvfderiv R (ρ i) p (V p) = 0 := by
        let A : Fin n → TimeCut.Model →L[ℝ] ℝ := fun i => mfderiv R 𝓘(ℝ,ℝ) (ρ i) p
        let v : TimeCut.Model := V p
        have hA : ∑ i, A i = 0 := hd'
        have hs : (∑ i, A i) v = ∑ i, A i v := by simp
        exact hs.symm.trans (DFunLike.congr_fun hA v)
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hsum p (hLW hp),one_mul,hv,add_zero]
    · refine (Finset.sum_eq_zero fun i _ => ?_).trans (hD₀ p hp).symm
      rw [hD₀ p hp,h₀ p hp,map_zero,mul_zero,add_zero]
  have h₂ (p : N) : ∑ i, ρ i p * F p = F p := by
    by_cases hp : p ∈ L
    · rw [← Finset.sum_mul,hsum p (hLW hp),one_mul]
    · simp only [hF₀ p hp,mul_zero,Finset.sum_const_zero]
  have h₃ (s) : ∫ q, F (l s q) ∂h.sliceVolume b s =
      ∑ i, ∫ q, ρ i (l s q) * F (l s q) ∂h.sliceVolume b s := by
    rw [← integral_finsetSum _ fun i _ => hint' i s]
    exact integral_congr_ae (Eventually.of_forall fun q => (h₂ _).symm)
  calc
    _ = ∑ i, ∫ p, (ρ i p * divergence hg V p + mvfderiv R (ρ i) p (V p))
        ∂hg.volumeMeasure b₀ := by
      rw [← integral_finsetSum _ fun i _ => hint i]
      exact integral_congr_ae (Eventually.of_forall fun p => (h₁ p).symm)
    _ = _ := by
      rw [Finset.sum_congr rfl fun i _ => hloc i,Finset.sum_sub_distrib,← h₃,← h₃]

end Curvature.Coarea.TemporalSlab
