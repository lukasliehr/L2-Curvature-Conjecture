import Curvature.Coulomb.Data.SlotArrays

/-!
# Limits of weak covariant derivatives on `ℝ³`

For Lemma `st:fd043-1:window-spaces`. In every chart of the maximal atlas the entries of a field
are combinations of its Cartesian entries with coefficients that are continuous on the chart.
Convergence of the Cartesian arrays in `Lᵖ`, `p ≥ 2`, therefore gives local `L²` convergence of
the entries and of the connection terms, and weak covariant derivatives pass to the limit in all
charts at once.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients constantField)
open Chart (christoffel)
open Sobolev (TendstoLocalL2 HasWeakDeriv axis Domain)

local notation "I" => 𝓘(ℝ, X)

section Local

variable {d : ℕ} {Ω : Opens (Domain d)} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local `L²` convergence of measurable approximants. -/
structure LocalLimit (Ω : Opens (Domain d)) (f : ℕ → Domain d → E) (u : Domain d → E) : Prop where
  tendsto : TendstoLocalL2 Ω f atTop u
  measurable : ∀ n, ∀ K ⊆ (Ω : Set (Domain d)), IsCompact K →
    AEStronglyMeasurable (f n) (volume.restrict K)

variable {f f' : ℕ → Domain d → E} {u u' : Domain d → E}

omit [NormedSpace ℝ E] in
theorem LocalLimit.add (h : LocalLimit Ω f u) (h' : LocalLimit Ω f' u') :
    LocalLimit Ω (fun n x => f n x + f' n x) fun x => u x + u' x where
  tendsto K hK hk := by
    obtain ⟨hu, ht⟩ := h.tendsto K hK hk
    obtain ⟨hu', ht'⟩ := h'.tendsto K hK hk
    refine ⟨hu.add hu', ?_⟩
    have hs := ht.add ht'
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
      fun n => ?_
    have he : (fun x => f n x + f' n x) - (fun x => u x + u' x) = (f n - u) + (f' n - u') := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    dsimp only
    rw [he]
    exact eLpNorm_add_le ((h.measurable n K hK hk).sub hu.1) ((h'.measurable n K hK hk).sub hu'.1)
      (by norm_num)
  measurable n K hK hk := (h.measurable n K hK hk).add (h'.measurable n K hK hk)

theorem LocalLimit.clm (h : LocalLimit Ω f u) {M : Domain d → E →L[ℝ] F} (hM : ContinuousOn M Ω) :
    LocalLimit Ω (fun n x => M x (f n x)) fun x => M x (u x) := by
  have hm {K : Set (Domain d)} (hK : K ⊆ Ω) (hk : IsCompact K) {v : Domain d → E}
      (hv : AEStronglyMeasurable v (volume.restrict K)) :
      AEStronglyMeasurable (fun x => M x (v x)) (volume.restrict K) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      ((hM.mono hK).aestronglyMeasurable hk.measurableSet) hv
  refine ⟨fun K hK hk => ?_, fun n K hK hk => hm hK hk (h.measurable n K hK hk)⟩
  obtain ⟨hu, ht⟩ := h.tendsto K hK hk
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hM.mono hK)
  refine ⟨hu.of_le_mul (c := C) (hm hK hk hu.1) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact (M x).le_of_opNorm_le (hC x hx) _
  · have hs := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ht (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, ← map_sub]
    exact (M x).le_of_opNorm_le (hC x hx) _

end Local

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I X} {χ : OpenPartialHomeomorph X X}

/-- The coordinate frame of a chart, read on its target. -/
def frameVector (χ : OpenPartialHomeomorph X X) (v y : X) : X := constantField χ v (χ.symm y)

theorem frameVector_continuous (hχ : χ ∈ maximalAtlas I ∞ X) (v : X) :
    ContinuousOn (frameVector χ v) χ.target := by
  have h := contMDiffOn_vectorSpace_iff_contDiffOn.mp (Atlas.constantField_smooth hχ v)
  exact h.continuousOn.comp χ.continuousOn_symm χ.mapsTo_symm

/-- The entries in a chart as a function of the Cartesian array. -/
def entryMap (χ : OpenPartialHomeomorph X X) (J : Fin i → Fin 3) (y : X) : Slots i V →L[ℝ] V :=
  ∑ K : Fin i → Fin 3, (∏ k, frameVector χ (axes (J k)) y (K k)) •
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin i → Fin 3 => V) K

theorem entryMap_apply (U : Field X V i) (J : Fin i → Fin 3) (y : X) :
    entryMap χ J y (slotArray U (χ.symm y)) = entry χ U J y := by
  rw [entry, field_sum U, entryMap, _root_.sum_apply]
  rfl

theorem entryMap_continuous (hχ : χ ∈ maximalAtlas I ∞ X) (J : Fin i → Fin 3) :
    ContinuousOn (entryMap (V := V) χ J) χ.target := by
  refine continuousOn_finsetSum _ fun K _ => ContinuousOn.smul
    (f := fun y => ∏ k, frameVector χ (axes (J k)) y (K k))
      (continuousOn_finsetProd _ fun k _ => ?_)
    continuousOn_const
  exact (EuclideanSpace.proj (K k) : X →L[ℝ] ℝ).continuous.comp_continuousOn
    (frameVector_continuous hχ _)

/-- The connection terms in a chart as a function of the Cartesian array. -/
def slotsMap (g : BilinearField I X) (χ : OpenPartialHomeomorph X X) (a : Fin 3)
    (J : Fin i → Fin 3) (y : X) : Slots i V →L[ℝ] V :=
  ∑ j, ∑ k, axes.dualBasis k (christoffel (coefficients χ g) y (axes a) (axes (J j))) •
    entryMap χ (update J j k) y

theorem slotsMap_apply (U : Field X V i) (a : Fin 3) (J : Fin i → Fin 3) (y : X) :
    slotsMap g χ a J y (slotArray U (χ.symm y)) = slots g χ U a J y := by
  simp only [slotsMap, slots, _root_.sum_apply, _root_.smul_apply,
    entryMap_apply]

theorem slotsMap_continuous (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ X) (a : Fin 3)
    (J : Fin i → Fin 3) : ContinuousOn (slotsMap (V := V) g χ a J) χ.target := by
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_
  refine ContinuousOn.smul (f := fun y => axes.dualBasis k (christoffel (coefficients χ g) y
    (axes a) (axes (J j)))) ?_ (entryMap_continuous (V := V) hχ _)
  have hs := (hg.toSmoothMetric.chart_metric hχ).smooth_christoffel.continuousOn
  exact (LinearMap.toContinuousLinearMap (axes.dualBasis k)).continuous.comp_continuousOn
    ((hs.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- Weak covariant derivatives pass to limits of the Cartesian arrays. -/
theorem WeakCov.closed (hg : IsRiemannian I g) {U : Field X V i} {W : Field X V (i+1)}
    {u : ℕ → Field X V i} {w : ℕ → Field X V (i+1)} {p q : ℝ≥0∞} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : ∀ n, WeakCov g (u n) (w n))
    (hu : ∀ n, MemLp (slotArray (u n)) p (volumeMeasure hg))
    (hw : ∀ n, MemLp (slotArray (w n)) q (volumeMeasure hg))
    (hU : MemLp (slotArray U) p (volumeMeasure hg)) (hW : MemLp (slotArray W) q (volumeMeasure hg))
    (tu : Tendsto (fun n => eLpNorm (slotArray (u n) - slotArray U) p (volumeMeasure hg)) atTop
      (𝓝 0))
    (tw : Tendsto (fun n => eLpNorm (slotArray (w n) - slotArray W) q (volumeMeasure hg)) atTop
      (𝓝 0)) : WeakCov g U W := by
  intro χ hχ a J
  have hl {j : ℕ} {r : ℝ≥0∞} (hr : 2 ≤ r) {Z : Field X V j} {z : ℕ → Field X V j}
      (hz : ∀ n, MemLp (slotArray (z n)) r (volumeMeasure hg))
      (hZ : MemLp (slotArray Z) r (volumeMeasure hg))
      (t : Tendsto (fun n => eLpNorm (slotArray (z n) - slotArray Z) r (volumeMeasure hg)) atTop
        (𝓝 0)) : LocalLimit ⟨χ.target, χ.open_target⟩ (fun n => slotArray (z n) ∘ χ.symm)
          (slotArray Z ∘ χ.symm) := by
    refine ⟨Hilbert.ManifoldEnergy.chart_localL2 hg hχ hr hz hZ t, fun n K hK hk => ?_⟩
    obtain ⟨c, -, hc⟩ := Hilbert.ManifoldEnergy.chart_lp_bound (E := Slots j V) hg hχ hk hK
    exact (hc (hz n)).1.1
  have h₁ := (hl hp hu hU tu).clm (entryMap_continuous hχ J)
  have h₂ := ((hl hq hw hW tw).clm (entryMap_continuous hχ (Fin.cons a J))).add
    ((hl hp hu hU tu).clm (slotsMap_continuous hg hχ a J))
  simp only [comp_apply, entryMap_apply, slotsMap_apply] at h₁ h₂
  exact HasWeakDeriv.closed (fun n => h n χ hχ a J) h₁.tendsto h₂.tendsto

end Curvature.Coulomb
