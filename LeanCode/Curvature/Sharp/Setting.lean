import Curvature.Sharp.Background
import Curvature.Sharp.Setting.Action
import Curvature.Sharp.Setting.Mixed
import Curvature.Sharp.Setting.Slices

/-!
# Standing notation and realizations for the sharp theorem

Definition 23.1 (`st:sharp-a:setting`). Steps 1–3 are proved in
`Setting.Action`, `Setting.Mixed`, `Setting.Slices` and their imports.
Step 4 uses the same radial cutoff as the heat bands. The normalization
and the real restriction on frequency representatives are the ones
used by `Sobolev.integral_plancherel` and `Sobolev.Hs.realSpace`.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

theorem time_range {T : ℝ} (hT : T ∈ Ioc (0:ℝ) 1) :
    time T univ ∈ Ioc (0:ℝ≥0∞) 1 := by
  rw [time_mass]
  exact ⟨ENNReal.ofReal_pos.mpr hT.1,by simpa using ENNReal.ofReal_le_ofReal hT.2⟩

theorem slab_closed (T : ℝ) :
    slab T = (volume : Measure (ℝ × X)).restrict (Icc 0 T ×ˢ univ) := by
  change _ = (volume.prod volume).restrict (Icc 0 T ×ˢ (univ : Set X))
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem cutoff_exists : ∃ C : Cutoff, C.χF = Sobolev.cutoff :=
  ⟨Heat.Bands.Cutoff.standard,rfl⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- A Borel representative of the slab data defines the time-dependent
plane class. Its sections recover the original data almost everywhere. -/
theorem bochner_slices [SeparableSpace E] {T : ℝ} {u : ℝ × X → E}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T)) (h : tx T q 2 u < ⊤) :
    ∃ F : ℝ → L2Class 2 E, MemLp F q (time T) ∧ eLpNorm F q (time T) = tx T q 2 u ∧
      ∀ᵐ t ∂time T, ⇑(F t) =ᵐ[volume] fun x => u (t,x) := by
  have he := hu.ae_eq_mk
  rw [tx_congr q 2 he] at h ⊢
  obtain ⟨hm,hn,hs⟩ := tx_two_slice hq hu.stronglyMeasurable_mk h
  refine ⟨_,hm,hn,?_⟩
  filter_upwards [hs,Measure.ae_ae_of_ae_prod he] with t ht ht'
  exact ht.2.trans (EventuallyEq.symm ht')

section Complex
variable [InnerProductSpace ℂ E]

theorem hSize_lower {s r a : ℝ} (h : r ≤ s) (f : H s E) :
    hSize a (Hs.lower h f).frequency = hSize a f.frequency :=
  hSize_congr a (Hs.frequency_lower h f)

theorem frequency_sum [CompleteSpace E] (f : L1Class E) (g : L2Class 2 E) :
    (l1 E f + l2 E g).frequency =ᵐ[volume] fun ξ => 𝓕 (f : X → E) ξ + (𝓕 g : L2Class 2 E) ξ := by
  refine (Hs.frequency_add _ _).trans ?_
  filter_upwards [frequency_l1 f,frequency_l2 g] with ξ hf hg
  rw [Pi.add_apply, hf, hg]

end Complex

theorem real_sum_action [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : L1Class E) (g : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-2) (realL1 E f + realL2 E g).val φ =
      ∫ x, φ x • Complexified.embed (f x + g x) := by
  refine (sum_action (embedL1 f) (Sobolev.embedL2 g) φ).trans (integral_congr_ae ?_)
  filter_upwards [embedL1_ae f,Sobolev.embedL2_ae g] with x hf hg
  rw [hf,hg,map_add]

end Curvature.Sharp
