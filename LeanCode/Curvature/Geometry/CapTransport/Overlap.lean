import Curvature.Geometry.CapTransport.Metric

/-!
# Comparing extensions on a chart overlap

Apply the mixed transformation law to any two representatives,
including their chosen metric extensions. Reconstruct the derivative
as a tensor in the original fibre, using the new leading input slot.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Cap.Rep

open Chart Tensor

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r s}
    {A B : SmoothChart I M} (R : Rep A g b F p) (T : Rep B g b F p)
    (ha : HasChartExtensions I I (id : M → M))

include ha in
theorem pullback (P : Change I A.chart B.chart p) :
    ∃ U : Set E, A.chart.extend I p ∈ (A.chart.extend I).target ∩ U ∧
      U ⊆ R.domain ∧ U ⊆ P.domain ∧
      MetricPullbackOn P.f R.metric T.metric ((A.chart.extend I).target ∩ U) U T.domain := by
  let U := R.domain ∩ (P.domain ∩ P.f ⁻¹' T.domain)
  have ho : IsOpen U := R.regular.isOpen.inter
    (P.smooth.continuousOn.isOpen_inter_preimage P.open_domain T.regular.isOpen)
  have hu : A.chart.extend I p ∈ (A.chart.extend I).target ∩ U :=
    ⟨(A.chart.extend I).map_source (by rw [A.chart.extend_source]; exact R.source), R.mem,
      P.mem, by rw [mem_preimage, P.agrees p R.source P.mem]; exact T.mem⟩
  refine ⟨U, hu, inter_subset_left, fun _ h => h.2.1, R.regular.mono ho inter_subset_left,
    T.regular, P.smooth.mono (fun _ h => h.2.1), A.unique.inter ho, inter_subset_right,
    fun _ h => h.2.2.2, rfl, ?_⟩
  intro x hx u v
  obtain ⟨q, hq, rfl⟩ := (A.chart.extend I).surjOn hx.1
  rw [A.chart.extend_source] at hq
  have hw : A.chart.extend I q ∈ P.domain := hx.2.2.1
  have ht : B.chart.extend I q ∈ T.domain := by
    rw [← P.agrees q hq hw]
    exact hx.2.2.2
  obtain ⟨u, rfl⟩ := (A.invertible ha hq).surjective u
  obtain ⟨v, rfl⟩ := (A.invertible ha hq).surjective v
  rw [P.agrees _ hq hw, A.derivative B P hq hw, A.derivative B P hq hw]
  exact ((R.recenter hq hx.2.1).evaluate ha u v).trans
    ((T.recenter (P.mapsTo q hq hw) ht).evaluate ha u v).symm

/-- The transformation law for the tensor with the new slot evaluated
on the same arbitrary tangent vector on both sides. -/
theorem corrected_transition (P : Change I A.chart B.chart p)
    (Q : Change I B.chart A.chart p) (v : TangentSpace I p) :
    corrected b T.metric T.tensor (B.chart.extend I p) (B.D p v) =
      Tensor.act (transition (A.basis ha R.source b) (B.basis ha T.source b))
        (transition (B.basis ha T.source b) (A.basis ha R.source b))
        (corrected b R.metric R.tensor (A.chart.extend I p) (A.D p v)) := by
  obtain ⟨U, hx, hu, hp, hP⟩ := R.pullback T ha P
  obtain ⟨V, hy, hv, hq, hQ⟩ := T.pullback R ha Q
  have he := P.agrees p R.source P.mem
  have hy' : P.f (A.chart.extend I p) ∈ (B.chart.extend I).target ∩ V := he.symm ▸ hy
  have he' : Q.f (P.f (A.chart.extend I p)) = A.chart.extend I p := by
    rw [he, Q.agrees p T.source Q.mem]
  have hi (w : E) :
      fderiv ℝ Q.f (P.f (A.chart.extend I p)) (fderiv ℝ P.f (A.chart.extend I p) w) = w := by
    obtain ⟨u, rfl⟩ := (A.invertible ha R.source).surjective w
    rw [he, A.derivative B P R.source P.mem, B.derivative A Q T.source Q.mem]
  have hg : T.tensor ∘ P.f =ᶠ[𝓝[(A.chart.extend I).target ∩ U] (A.chart.extend I p)]
      fun x => Tensor.act (frameMatrix b (fderiv ℝ P.f x))
        (frameMatrix b (fderiv ℝ Q.f (P.f x))) (R.tensor x) := by
    have hn := (hP.contDiffAt hx).continuousAt.preimage_mem_nhds
      (hQ.source.isOpen.mem_nhds hy'.2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x h₁ h₂
    obtain ⟨z, hz, rfl⟩ := (A.chart.extend I).surjOn h₁.1
    rw [A.chart.extend_source] at hz
    have hw := hp h₁.2
    have hz' := P.mapsTo z hz hw
    have hw' : B.chart.extend I z ∈ V := by rw [← P.agrees _ hz hw]; exact h₂
    have hr : R.tensor (A.chart.extend I z) = entries b F A (A.chart.extend I z) :=
      (R.recenter hz (hu h₁.2)).at_center
    have ht : T.tensor (B.chart.extend I z) = entries b F B (B.chart.extend I z) :=
      (T.recenter hz' (hv hw')).at_center
    rw [Function.comp_apply, P.agrees _ hz hw, hr, ht]
    exact entries_change b F A B ha P Q hz hz' hw (hq hw')
  have H := corrected_change b hP hQ hx hy' he' hi
    (fun i j => (R.smooth i j).mono hu) (fun i j => (T.smooth i j).mono hv) hg (A.D p v)
  rw [he, A.derivative B P R.source P.mem, A.transition_eq B ha P b R.source T.source P.mem,
    B.transition_eq A ha Q b T.source R.source Q.mem] at H
  exact H

/-- Rebuild the derivative in the ambient fibre at `p`. -/
def value : Tensor (TangentSpace I p) r (s + 1) :=
  (components (A.basis ha R.source b) r (s + 1)).symm fun ij =>
    advance b R.metric R.tensor (A.chart.extend I p) ij.1 ij.2

theorem insert_value (v : TangentSpace I p) (i : Fin r → ι) (j : Fin s → ι) :
    components (A.basis ha R.source b) r s (Tensor.insert 0 v (R.value ha)) (i, j) =
      corrected b R.metric R.tensor (A.chart.extend I p) (A.D p v) i j := by
  rw [insert_first]
  simp only [value, LinearEquiv.apply_symm_apply, advance, Matrix.of_apply,
    Fin.cons_zero, Fin.tail_cons]
  let L := Cap.directionForm b R.metric R.tensor (A.chart.extend I p) i j
  have H := congrArg (fun z => L (A.D p z)) ((A.basis ha R.source b).sum_repr v)
  simp only [map_sum, map_smul, A.D_basis, smul_eq_mul] at H
  simpa only [Module.Basis.dualBasis_apply] using! H

theorem value_eq (P : Change I A.chart B.chart p) (Q : Change I B.chart A.chart p) :
    R.value ha = T.value ha := by
  let c := B.basis ha T.source b
  apply (components c r (s + 1)).injective
  funext ij
  obtain ⟨i, j⟩ := ij
  have hv := R.corrected_transition T ha P Q (c (j 0))
  rw [← Fin.cons_self_tail j, ← Tensor.insert_basis, ← Tensor.insert_basis]
  rw [components_transition (A.basis ha R.source b), T.insert_value]
  simp only [R.insert_value]
  rw [hv, act_apply]

end Curvature.Cap.Rep
