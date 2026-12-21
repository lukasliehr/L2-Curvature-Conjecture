import Curvature.Cartan.Represented.Coarea.Slab

/-!
# Spacetime volume of a phase cut

In st:cartan-wave:represented the area measures on included times are
unchanged. Time integration removes the at most two non-interior
points of an arbitrary interval, including an empty or singleton cut.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace CutCoarea

theorem finite_ends {K : Set ℝ} (hK : K.OrdConnected) : (K \ interior K).Finite := by
  refine (finite_singleton (sSup K) |>.insert (sInf K)).subset ?_
  intro r hr
  by_cases hl : ∀ a ∈ K, r ≤ a
  · exact Or.inl (IsLeast.csInf_eq (show IsLeast K r from ⟨hr.1,fun _ ha => hl _ ha⟩)).symm
  by_cases hu : ∀ b ∈ K, b ≤ r
  · exact Or.inr (IsGreatest.csSup_eq (show IsGreatest K r from ⟨hr.1,fun _ hb => hu _ hb⟩)).symm
  push Not at hl hu
  obtain ⟨a,ha,har⟩ := hl
  obtain ⟨b,hb,hrb⟩ := hu
  exact False.elim (hr.2 (interior_maximal (Ioo_subset_Icc_self.trans
    (hK.out ha hb)) isOpen_Ioo ⟨har,hrb⟩))

theorem time_ae {K : Set ℝ} (hK : K.OrdConnected) : K =ᵐ[volume] interior K := by
  have H : ∀ᵐ r : ℝ ∂volume, r ∉ K \ interior K := by
    simpa [ae_iff] using! (finite_ends hK).measure_zero volume
  filter_upwards [H] with r hr
  exact propext ⟨fun h => of_not_not fun h' => hr ⟨h,h'⟩,fun h => interior_subset h⟩

end CutCoarea

namespace PhaseFamily
open CutCoarea Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Angular.Sphere)
variable [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E)
local instance leafCountable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local notation "B" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {f : M → ℝ≥0∞}

theorem restrict_lintegral (hf : Measurable f) :
    (∫⁻ p in t ⁻¹' P.cut γ, f p ∂h.spacetime e) =
      ∫⁻ r in interior (P.cut γ), ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slab.slice B r := by
  have hn := h.slab.lapse_continuous.measurable.ennreal_ofReal
  have hw := (P.cut_ord γ).measurableSet
  have hm := hw.preimage h.slab.clock.continuous.measurable
  rw [← lintegral_indicator hm,ReferenceSlab.spacetime,h.slab.coarea e B (hf.indicator hm),
    ← Measure.restrict_congr_set (time_ae (P.cut_ord γ)),
    ← Measure.restrict_restrict_of_subset (P.cut_sub γ),← lintegral_indicator hw]
  refine setLIntegral_congr_fun J.connected.measurableSet fun r hr => ?_
  let c : J := ⟨r,hr⟩
  have H := h.slab.lintegral_slice B c (f := fun p =>
    (t ⁻¹' P.cut γ).indicator f p * ENNReal.ofReal (lapse I g t p)) ((hf.indicator hm).mul hn)
  refine H.trans ?_
  by_cases hk : r ∈ P.cut γ
  · rw [indicator_of_mem hk]
    refine Eq.trans ?_ (h.slab.lintegral_slice B c (f := fun p =>
      f p * ENNReal.ofReal (lapse I g t p)) (hf.mul hn)).symm
    exact lintegral_congr fun x => by
      rw [indicator_of_mem (show inclusion J t c x ∈ t ⁻¹' P.cut γ by
        rw [mem_preimage,h.slab.level]; exact hk)]
  · rw [indicator_of_notMem hk]
    apply (lintegral_congr _).trans lintegral_zero
    intro x
    rw [indicator_of_notMem (show inclusion J t c x ∉ t ⁻¹' P.cut γ by
      rw [mem_preimage,h.slab.level]; exact hk),zero_mul]

variable (hi : (interior (P.cut γ)).Nonempty)

private theorem same_volume {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {f g : BilinearField S N} (hf : SmoothMetric S f) (hg : SmoothMetric S g) (he : f = g) :
    hf.volumeMeasure B = hg.volumeMeasure B := by subst g; rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_volume (r : P.timeDomain γ hi) :
    (P.open_slab γ hi).sliceVolume B r = h.slab.sliceVolume B (P.index γ hi r) :=
  same_volume ((P.open_slab γ hi).slice_metric r).toSmoothMetric
    (h.slab.slice_metric _).toSmoothMetric (P.leaf_metric γ hi r)

theorem open_lintegral (hf : Measurable f) :
    (∫⁻ p in t ⁻¹' P.cut γ, f p ∂h.spacetime e) =
      ∫⁻ q, f q.val ∂(P.open_slab γ hi).dV e := by
  let T := P.open_slab γ hi
  rw [P.restrict_lintegral γ e hf]
  refine Eq.trans ?_ (T.coarea e B (hf.comp measurable_subtype_coe)).symm
  refine setLIntegral_congr_fun isOpen_interior.measurableSet fun r hr => ?_
  let s : P.timeDomain γ hi := ⟨r,hr⟩
  have H := h.slab.lintegral_slice B (P.index γ hi s)
    (f := fun p => f p * ENNReal.ofReal (lapse I g t p))
    (hf.mul h.slab.lapse_continuous.measurable.ennreal_ofReal)
  have H' := T.lintegral_slice B s (f := fun q => f q.val *
    ENNReal.ofReal (lapse I (metric (P.region γ) g) (t ∘ Subtype.val) q))
    ((hf.comp measurable_subtype_coe).mul T.lapse_continuous.measurable.ennreal_ofReal)
  refine H.trans (Eq.trans ?_ H'.symm)
  unfold T
  rw [P.slice_volume γ hi s]
  exact lintegral_congr fun x => by rw [P.lapse_eq]; rfl

end PhaseFamily
end Curvature.Cartan
