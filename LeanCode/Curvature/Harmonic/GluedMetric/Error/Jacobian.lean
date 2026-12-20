import Curvature.Harmonic.ComposeCutoff.Slots
import Curvature.Harmonic.MetricChange.Calculus
import Curvature.Harmonic.Transition.Inverse.Basic

/-!
# Jacobian convergence on a fixed patch

For `st:fd019-3:glued-metric`, the columns of the Jacobian are first
derivatives of the coordinate map. Appending a direction to an ordered
list gives precisely that column after differentiating the Jacobian.
All norm convergence statements use the same patch and representatives.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.GluedMetric

open Extension.Ball.Density
open FixedChart (MetricField Strong)
open MetricChange (jac smooth_jac)
open Mixed (slot classical_eq_slot)
open RicciCoordinates (Mat)
open Sobolev (Gradient axis directional)
open Weighted (StringIndex directions)
open Transition (strong_of_eqOn)

variable {E : Type*} [NormedAddCommGroup E] {U V : Set X} {p : ℝ≥0∞}
    {f : ℕ → X → X} {u : X → X} {x : X} {m : ℕ}

/-- The middle exponent is ∞ for the Jacobian and 2 for the metric. -/
structure FieldLimit (U : Set X) (p : ℝ≥0∞) (A : ℕ → MetricField) (B : MetricField) : Prop where
  value : Strong (volume.restrict U) ⊤ A B
  first : Strong (volume.restrict U) p (fun n => D₁ (A n)) (D₁ B)
  second : Strong (volume.restrict U) 2 (fun n => D₂ (A n)) (D₂ B)

theorem row_strong [NormedSpace ℝ E] [hp : Fact (1 ≤ p)]
    {F : ℕ → X → Gradient 3 E} {G : X → Gradient 3 E}
    (h : ∀ i, Strong (volume.restrict U) p (fun n x => F n x i) (fun x => G x i)) :
    Strong (volume.restrict U) p F G := by
  refine ⟨fun n => memLp_piLp_iff.mpr fun i => (h i).mem n,
    memLp_piLp_iff.mpr fun i => (h i).limit,?_⟩
  exact tendsto_gradient_of_entries hp.out
    (fun n i => (((h i).mem n).sub (h i).limit).1) (fun i => (h i).tendsto)

theorem mem_inner {v : X → E} (ho : IsOpen U) (hk : IsCompact (closure U))
    (hs : closure U ⊆ V) (hv : ContinuousOn v V) (p : ℝ≥0∞) : MemLp v p (volume.restrict U) := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hv.mono hs)
  exact MemLp.of_bound ((hv.mono (subset_closure.trans hs)).aestronglyMeasurable ho.measurableSet)
    C ((ae_restrict_mem ho.measurableSet).mono fun x hx => hC x (subset_closure hx))

theorem uniform_inner {g : ℕ → X → E} {v : X → E}
    (ho : IsOpen U) (hk : IsCompact (closure U)) (hs : closure U ⊆ V)
    (hg : ∀ n, ContinuousOn (g n) V) (hv : ContinuousOn v V)
    (ht : TendstoUniformlyOn g v atTop U) : Strong (volume.restrict U) ⊤ g v := by
  refine ⟨fun n => mem_inner ho hk hs (hg n) _,mem_inner ho hk hs hv _,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Mixed.sup_of_uniform ht) (fun _ => zero_le) fun n => ?_
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound ((ae_restrict_mem ho.measurableSet).mono
    fun x hx => le_iSup₂_of_le x hx le_rfl)

private def column (j : Fin 3) : Mat 3 →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 fun i => A i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem last_derivative (l : List X) (v : X) (u : X → X) :
    directional (l ++ [v]) u = directional l (fun y => fderiv ℝ u y v) := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append,directional,ih]

private theorem column_slot (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (σ : StringIndex m) (j : Fin 3) (hx : x ∈ U) :
    column j (slot σ (jac u) x) = slot (Fin.snoc σ j) u x := by
  have hj := smooth_jac ho hu
  have he : column j (slot σ (jac u) x) = slot σ (column j ∘ jac u) x := by
    erw [slot,slot,(column j).iteratedFDeriv_comp_left (hj.contDiffAt (ho.mem_nhds hx))
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
    rfl
  erw [he,← classical_eq_slot ho ((column j).contDiff.comp_contDiffOn hj) σ hx,
    ← classical_eq_slot ho hu _ hx]
  change directional (directions σ) (column j ∘ jac u) x =
    directional (directions (Fin.snoc σ j : StringIndex (m+1))) u x
  have hd : directions (Fin.snoc σ j : StringIndex (m+1)) = directions σ ++ [axis j] := by
    simp only [directions,List.ofFn_succ' (Fin.snoc σ j : StringIndex (m+1)),
      Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,List.map_append,List.map_cons,List.map_nil]
    rfl
  rw [hd,last_derivative]
  rfl

private theorem slot_jac [Fact (1 ≤ p)] (ho : IsOpen U)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hu : ContDiffOn ℝ ∞ u U) (σ : StringIndex m)
    (h : ∀ τ : StringIndex (m+1), Strong (volume.restrict U) p
      (fun n => slot τ (f n)) (slot τ u)) :
    Strong (volume.restrict U) p (fun n => slot σ (jac (f n))) (slot σ (jac u)) := by
  refine Strong.matrix fun i j => strong_of_eqOn
    ((h (Fin.snoc σ j)).comp (EuclideanSpace.proj i)) ho ?_ ?_
  · exact fun n _ hx => congrArg (fun w : X => w i) (column_slot ho (hf n) σ j hx).symm
  · exact fun _ hx => congrArg (fun w : X => w i) (column_slot ho hu σ j hx).symm

private theorem one_slot {v : MetricField} (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (i : Fin 3) (hx : x ∈ U) :
    slot ![i] v x = D₁ v x i := by
  rw [← classical_eq_slot ho hv _ hx]
  rfl

private theorem two_slots {v : MetricField} (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (i j : Fin 3) (hx : x ∈ U) :
    slot ![i,j] v x = D₂ v x i j := by
  rw [← classical_eq_slot ho hv _ hx]
  exact H_apply (hv.contDiffAt (ho.mem_nhds hx)) (axis i) (axis j)

/-- Uniform convergence through two derivatives of f and L²
convergence through three give the two required Jacobian orders. -/
theorem jacobian_limit (ho : IsOpen U) (hv : IsOpen V) (hk : IsCompact (closure U))
    (hs : closure U ⊆ V) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) V) (hu : ContDiffOn ℝ ∞ u V)
    (hm : Mixed U f u) : FieldLimit U ⊤ (fun n => jac (f n)) (jac u) := by
  have hsub := subset_closure.trans hs
  have hF (n) := (hf n).mono hsub
  have hU := hu.mono hsub
  have htop {m : ℕ} (hm' : m ≤ 2) (σ : StringIndex m) :
      Strong (volume.restrict U) ⊤ (fun n => slot σ (f n)) (slot σ u) :=
    uniform_inner ho hk hs (fun n => Mixed.slot_continuous hv (hf n) σ)
      (Mixed.slot_continuous hv hu σ) (hm.uniform_slot ho (.of_forall hF) hU hm' σ)
  have htwo (σ : StringIndex 3) :
      Strong (volume.restrict U) 2 (fun n => slot σ (f n)) (slot σ u) :=
    ⟨fun n => mem_inner ho hk hs (Mixed.slot_continuous hv (hf n) σ) _,
      mem_inner ho hk hs (Mixed.slot_continuous hv hu σ) _,
      hm.two_slot ho (.of_forall hF) hU le_rfl σ⟩
  refine ⟨?_,row_strong fun i => ?_,row_strong fun i => row_strong fun j => ?_⟩
  · simpa only [Mixed.slot_zero] using slot_jac ho hF hU (m := 0) default
      (htop (by decide))
  · exact strong_of_eqOn (slot_jac ho hF hU ![i] (htop le_rfl)) ho
      (fun n _ hx => one_slot ho (smooth_jac ho (hF n)) i hx)
      (fun _ hx => one_slot ho (smooth_jac ho hU) i hx)
  · exact strong_of_eqOn (slot_jac ho hF hU ![i,j] htwo) ho
      (fun n _ hx => two_slots ho (smooth_jac ho (hF n)) i j hx)
      (fun _ hx => two_slots ho (smooth_jac ho hU) i j hx)

end Curvature.Harmonic.GluedMetric
