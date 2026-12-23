import Curvature.Recovery.CapSetting
import Curvature.Recovery.Order.Budget
import Curvature.Recovery.Order.Faces
import Curvature.Recovery.Order.SliceSup
import Curvature.Recovery.WordLinear

/-!
# The quantities of the reference forcing

For Definition `st:fd178-1:datum`. For `G = □B` and `E_j = (d_J A - curl (d_J B))_{|J| = j}` these
are the norms of `d^{j+1} G` over the slab and of `dE_j, d²E_j` on the slices. The norm in
`L^∞_{t,x}` is the essential supremum for `dV = n dt dμ_t`. For continuous arrays on a cut of
positive length it is the supremum over all points, since null sets of `dV` are null in almost
every slice.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open DivCurl (arrayNorm arrayNorm_reindex)
open Harmonic (X)
open LapseWords (dW)
open SliceMeasurable (timeMeasure)

section Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*}

/-- `□U` entrywise, the wave operator of the empty word. For `U = B` it is `G = □B`. -/
abbrev waveField (U : M → κ → ℝ) : M → κ → ℝ := waveWord C U []

theorem box_smooth {f : M → ℝ} (hf : SmoothScalar I f) : SmoothScalar I (C.box f) := by
  have h : C.box f = (C.algebra.box ⟨f,hf⟩).1 := funext fun p => (C.ev_box p ⟨f,hf⟩).symm
  rw [h]
  exact (C.algebra.box ⟨f,hf⟩).2

variable {C} in
/-- The arrays `F_J = □(d_J U)` are smooth. -/
theorem SmoothArray.waveWord {U : M → κ → ℝ} (hU : SmoothArray I U) (W : List (Fin 3)) :
    SmoothArray I (waveWord C U W) := fun b => box_smooth C
  (Connection.Words.composite_smooth (e := fun i : Fin 3 => C.e i.succ)
    (fun i => C.smooth i.succ) W (hU b))

/-- The remainder of order zero is `E₀ = A - curl B`. -/
theorem jetError_nil (B : Fin 3 → M → Connection.Mat) (p : M)
    (a : (Fin 0 → Fin 3) × Fin 3 × Fin 4 × Fin 4) : jetError C B 0 p a = curlError C B p a.2 := by
  change wordError C B (List.ofFn a.1) p a.2 = curlError C B p a.2
  rw [List.ofFn_zero,wordError_nil]

/-- Derivatives of an array do not see a renaming of its entries. -/
theorem jet_rename {κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ' ≃ κ) (U : M → κ → ℝ) (r : ℕ)
    (p : M) : arrayNorm (jet C r (fun q b => U q (e b)) p) = arrayNorm (jet C r U p) := by
  rw [← arrayNorm_reindex ((Equiv.refl (Fin r → Fin 3)).prodCongr e) (jet C r U p)]
  exact congrArg arrayNorm (funext fun ⟨w,b⟩ => by rw [jet_apply]; exact (jet_apply C r p w _).symm)

/-- The lowered components `𝐑_{μναβ} = 𝓡(e_μ,e_ν,e_α,e_β)` of the curvature. -/
def loweredCurvature (p : M) (a : (Fin 4 × Fin 4) × Fin 4 × Fin 4) : ℝ :=
  C.metric.four p (C.e a.1.1 p) (C.e a.1.2 p) (C.e a.2.1 p) (C.e a.2.2 p)

/-- The lowered components and the matrix entries `(F_{μν})^α_β` have the same norms, with all
their derivatives, since lowering an index changes only constant signs. -/
theorem jet_lowered (r : ℕ) (p : M) : arrayNorm (jet C r (loweredCurvature C) p) =
    arrayNorm (jet C r (curvatureField C) p) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun ⟨w,a⟩ _ => ?_)
  have h : (fun q => loweredCurvature C q a) =
      fun q => Connection.sign a.2.1 * curvatureField C q a :=
    funext fun q => C.four_eq_F a.1.1 a.1.2 a.2.1 a.2.2 q
  rw [jet_apply,jet_apply,h,dW_const_mul C _ _ ((fields_smooth C).2.2.2.1 a),mul_pow,
    sq (Connection.sign _),Connection.sign_mul,one_mul]

end Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J) (B : Cartan.Potential I M)
  {κ : Type*} [Fintype κ]

namespace FramedSlab

/-- `‖d^{j+1} G‖_{L²(dV)}` with `G = □B` -/
def sizeG (m : ℕ) : ℝ≥0∞ := (h.over K).bulk (jet C (m + 1) (waveField C (matrices B.B)))

/-- `‖dE_j‖_{L^∞(L² ∩ L³)} + ‖d²E_j‖_{L^∞ L^{3/2}}` -/
def sizeR (m : ℕ) : ℝ≥0∞ :=
  (h.over K).mixedMeet (jet C 1 (jetError C B.B m)) ⊤ [2,3] +
    (h.over K).mixed ⊤ (3/2) (jet C 2 (jetError C B.B m))

/-- At order zero these are the norms of `E₀ = A - curl B`. -/
theorem sizeR_zero : h.sizeR K B 0 = (h.over K).mixedMeet (jet C 1 (curlError C B.B)) ⊤ [2,3] +
    (h.over K).mixed ⊤ (3/2) (jet C 2 (curlError C B.B)) := by
  have hn (r : ℕ) (p : M) :
      arrayNorm (jet C r (jetError C B.B 0) p) = arrayNorm (jet C r (curlError C B.B) p) := by
    rw [← jet_rename C (Equiv.uniqueProd (Fin 3 × Fin 4 × Fin 4) (Fin 0 → Fin 3))]
    exact congrArg (fun V => arrayNorm (jet C r V p))
      (funext fun q => funext fun a => jetError_nil C B.B q a)
  have hs (r : ℕ) (p : ℝ≥0∞) : (h.over K).slice p (jet C r (jetError C B.B 0)) =
      (h.over K).slice p (jet C r (curlError C B.B)) :=
    funext fun s => by simp only [Leaves.slice,hn]
  have hm (r : ℕ) (ps : List ℝ≥0∞) : (h.over K).meet (jet C r (jetError C B.B 0)) ps =
      (h.over K).meet (jet C r (curlError C B.B)) ps :=
    funext fun s => by simp only [Leaves.meet,hs]
  simp only [sizeR,Leaves.mixedMeet,Leaves.mixed,hs,hm]

variable [MeasurableSpace M] [BorelSpace M] (hJ : Long J)

/-- The norm in `L^∞_{t,x}` over the cut, the essential supremum for `dV`. -/
def essTotal (U : M → κ → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun p => arrayNorm (U p)) ⊤
    ((h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right))

variable [SecondCountableTopology M]

/-- For a continuous array the essential supremum for `dV` is the supremum over all points of the
cut, also at both caps. -/
theorem essTotal_eq (Q : ProductChart C (J.carrier ×ˢ univ)) (hK : K.left < K.right)
    {U : M → κ → ℝ} (hU : Continuous U) : h.essTotal K hJ U = (h.over K).total U := by
  have hc : Continuous fun p => arrayNorm (U p) := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hU).pow 2)
  have ht : Measurable t := C.clock.mdifferentiable.continuous.measurable
  have hI : MeasurableSet (t ⁻¹' Icc K.left K.right) := ht measurableSet_Icc
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ((ae_restrict_iff' hI).mpr (ae_of_all _ fun p hp => ?_))
    obtain ⟨x,hx⟩ : p ∈ range (j ⟨t p,K.subset hp⟩) := by
      rw [(h.level _).full]
      rfl
    have h₁ := le_iSup₂_of_le (f := fun (s : K.interval) x => ‖arrayNorm (U ((h.over K).map s x))‖ₑ)
      ⟨t p,hp⟩ x le_rfl
    refine le_trans (le_of_eq ?_) h₁
    exact congrArg (fun q => ‖arrayNorm (U q)‖ₑ) hx.symm
  · haveI (s : K.interval) : ((h.over K).measure s).IsOpenPosMeasure :=
      inferInstanceAs (h.leaves.measure (K.interval.inclusion K.subset s)).IsOpenPosMeasure
    rw [← (h.over K).sup_top fun s => hU.comp (h.level _).smooth.continuous,
      ← h.mixed_top Q K hK hU le_top]
    set c := h.essTotal K hJ U with hc'
    have hS : MeasurableSet {p | c < ‖arrayNorm (U p)‖ₑ} :=
      measurableSet_lt measurable_const hc.measurable.enorm
    have h₀ : ((h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right))
        {p | c < ‖arrayNorm (U p)‖ₑ} = 0 := by
      have h₁ := ae_iff.mp (ae_le_eLpNormEssSup (f := fun p => arrayNorm (U p))
        (μ := (h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right)))
      rw [← eLpNorm_exponent_top] at h₁
      simp only [not_le] at h₁
      exact h₁
    have hF : Measurable ({p | c < ‖arrayNorm (U p)‖ₑ}.indicator (1 : M → ℝ≥0∞)) :=
      measurable_one.indicator hS
    have h₁ := h.lintegral_slabVolume hJ K hF
    rw [lintegral_indicator_one hS,h₀] at h₁
    have hl : Measurable fun p => ENNReal.ofReal (lapse I g t p) :=
      (C.metric.toSmoothMetric.smooth_lapse C.clock
        C.timelike).mdifferentiable.continuous.measurable.ennreal_ofReal
    have hb := (h.borel.cut (K := K.interval) K.subset).integral _ (hF.mul hl)
    have h₂ := (lintegral_eq_zero_iff hb).mp h₁.symm
    refine essSup_le_of_ae_le _ (h₂.mono fun s hs => ?_)
    change (h.over K).slice ⊤ U s ≤ c
    have h₃ := (lintegral_eq_zero_iff
      ((hF.mul hl).comp (h.map_embedding (K.interval.inclusion K.subset s)).measurable)).mp hs
    refine essSup_le_of_ae_le _ (h₃.mono fun x hx => ?_)
    by_contra hn
    push Not at hn
    refine absurd hx ?_
    have h₄ : 0 < lapse I g t ((h.over K).map s x) := Curvature.lapse_pos (C.timelike _)
    have h₅ : (h.over K).map s x ∈ {p | c < ‖arrayNorm (U p)‖ₑ} := hn
    simp only [Function.comp_apply,Pi.mul_apply,Pi.zero_apply]
    change ¬ _ = _
    rw [show j (K.interval.inclusion K.subset s) x = (h.over K).map s x from rfl,
      indicator_of_mem h₅,Pi.one_apply,one_mul]
    exact (ENNReal.ofReal_pos.mpr h₄).ne'

end FramedSlab

end Curvature.Recovery
