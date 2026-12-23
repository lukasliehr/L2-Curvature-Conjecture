import Curvature.Connection.Setting.External
import Curvature.Geometry.Optical.Forms

/-!
# Frame components of covariant derivatives

For Lemma `st:a25-cap-data:conversion`. A covariant tensor field is evaluated on smooth vector
fields. The derivative of this function is the evaluation of the covariant derivative plus one
term for each differentiated input. In a smooth frame with `∇_{e_l} e_i = ρ_l^a_i e_a` this gives

`[∇F]_{l,K} = e_l [F]_K - ∑_j ∑_a ρ_l^a_{K j} [F]_{K[j ↦ a]}`.

The manifold may have faces and corners.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection (D)
open Function (update)
open Optical (value value_insert value_scalar)

variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
  {q : ℕ} {F : Cap.Ambient I M 0 q} {X : Fin q → ∀ y : M, TangentSpace I y}
  (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

set_option backward.isDefEq.respectTransparency false in
/-- The covariant derivative of a tensor on smooth vector fields. -/
theorem along_value {p : M} (R : Cap.Rep (Cap.preferred ha p) g b F p)
    (Z : ∀ y : M, TangentSpace I y) (hX : ∀ i, SmoothField I (X i)) :
    value (Cap.along ha g b Z F p) (fun i => X i p) =
      D I Z (fun x => value (F x) (fun i => X i x)) p -
        ∑ i, value (F p) (update (fun j => X j p) i (hg.vectorDerivative (X i) p (Z p))) := by
  letI := tangent_finite I p
  induction q with
  | zero =>
    have he : (fun x => value (F x) (fun i => X i x)) = fun x => Tensor.scalarEquiv _ (F x) := by
      funext x
      letI := tangent_finite I x
      exact value_scalar _ _
    rw [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,he,value_scalar,
      Connection.External.scalar ha R Z]
  | succ q ih =>
    let W : Cap.Ambient I M 0 q := fun x => Tensor.insert 0 (X 0 x) (F x)
    let Y : Fin q → ∀ y : M, TangentSpace I y := fun i => X i.succ
    obtain ⟨_,_,h₀⟩ := hX 0 p p (mem_extChartAt_source _)
    have H := ih (F := W) (X := Y) (R.localInsert ha h₀) (fun i => hX i.succ)
    have he : (fun x => value (W x) (fun i => Y i x)) =
        fun x => value (F x) (fun i => X i x) := by
      funext x
      letI := tangent_finite I x
      rw [show W x = _ from rfl,value_insert]
      exact congrArg (value (F x)) (Fin.cons_self_tail (fun i => X i x))
    have hi (B : Tensor (TangentSpace I p) 0 (q+1)) (v : TangentSpace I p) :
        value (Tensor.insert 0 v B) (fun j => Y j p) = value B (update (fun j => X j p) 0 v) := by
      rw [value_insert]
      exact congrArg (value B) (by funext j; cases j using Fin.cases <;> simp [Y])
    have hu (i : Fin q) :
        value (W p) (update (fun j => Y j p) i (hg.vectorDerivative (Y i) p (Z p))) =
          value (F p) (update (fun j => X j p) i.succ
            (hg.vectorDerivative (X i.succ) p (Z p))) := by
      unfold W
      rw [value_insert,Fin.cons_update]
      exact congrArg (fun w => value (F p) (update w i.succ
        (hg.vectorDerivative (X i.succ) p (Z p)))) (Fin.cons_self_tail (fun j => X j p))
    have hs (R S : Tensor (TangentSpace I p) 0 q) (w : Fin q → TangentSpace I p) :
        value (R + S) w = value R w + value S w := map_add _ _ _
    rw [he] at H
    simp only [hu] at H
    unfold W at H
    rw [Cartan.along_insert ha hg R (mem_univ p) Z (Y := X 0) (fun y _ => hX 0 y),hs,hi,hi,
      Function.update_eq_self] at H
    rw [Fin.sum_univ_succ]
    linarith!

include ha hg in
/-- The evaluation of a regular tensor on smooth vector fields is smooth. -/
theorem value_smooth (hF : Coarea.RegularTensor I b ∞ F) (hX : ∀ i, SmoothField I (X i)) :
    SmoothScalar I fun x => value (F x) fun i => X i x := by
  intro p a hp
  let A := Cap.preferred ha a
  have hp' : p ∈ A.chart.source := by rwa [extChartAt_source] at hp
  obtain ⟨R,-⟩ := Cap.exists_rep ha A hg hF hp'
  choose Y U hY using fun i => hX i p a hp
  refine ⟨fun y => ∑ J : Fin q → ι, R.tensor y Fin.elim0 J * ∏ i, b.dualBasis (J i) (Y i y),
    R.domain ∩ ⋂ i, U i,?_⟩
  have hU : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite fun i => (hY i).isOpen
  refine ⟨R.regular.isOpen.inter hU,⟨R.mem,mem_iInter.mpr fun i => (hY i).mem⟩,?_,?_⟩
  · refine ContDiffOn.sum fun J _ => ((R.smooth _ J).mono inter_subset_left).mul ?_
    refine contDiffOn_prod fun i _ => ?_
    exact (b.dualBasis (J i)).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hY i).smooth.mono fun y hy => mem_iInter.mp hy.2 i)
  · intro z hz hd
    have hz' : z ∈ A.chart.source := by rwa [extChartAt_source] at hz
    have hR : R.tensor (extChartAt I a z) = Cap.entries b F A (A.chart.extend I z) :=
      R.agrees ⟨(extChartAt I a).map_source hz,hd.1⟩
    have hv (i : Fin q) (J : Fin q → ι) : b.dualBasis (J i) (Y i (extChartAt I a z)) =
        (A.basis ha hz' b).dualBasis (J i) (X i z) := by
      rw [(hY i).eval hz (mem_iInter.mp hd.2 i),Cap.SmoothChart.dual_apply]
      rfl
    have he := congrArg (fun T => value T fun i => X i z)
      (Tensor.expansion (A.basis ha hz' b) (F z))
    simp only [value,map_sum,map_smul,Tensor.evaluate_elementary,smul_eq_mul,
      Finset.univ_eq_empty,Finset.prod_empty,one_mul,Function.comp_apply,
      Fintype.sum_subsingleton _ Fin.elim0] at he
    refine Eq.trans ?_ he.symm
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hR,Cap.entries_apply b F A ha hz']
    simp only [hv]

/-- The component `[F]_K` of a covariant tensor field in a frame. -/
def entry (e : κ → ∀ y : M, TangentSpace I y) (F : Cap.Ambient I M 0 q) (K : Fin q → κ)
    (p : M) : ℝ := value (F p) fun i => e (K i) p

variable {e : κ → ∀ y : M, TangentSpace I y} (he : ∀ i, SmoothField I (e i))

include ha hg he in
theorem entry_smooth (hF : Coarea.RegularTensor I b ∞ F) (K : Fin q → κ) :
    SmoothScalar I (entry e F K) := value_smooth ha hg hF fun i => he (K i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- In a basis of the tangent space these are the components of the tensor. -/
theorem entry_components [Fintype κ] [DecidableEq κ] {p : M} (B : Basis κ ℝ (TangentSpace I p))
    (hB : ∀ i, B i = e i p) (K : Fin q → κ) :
    entry e F K p = Tensor.components B 0 q (F p) (Fin.elim0,K) := by
  rw [Tensor.components_eq_evaluate,entry,value,Subsingleton.elim (B.dualBasis ∘ Fin.elim0)]
  exact congrArg (fun w => Tensor.evaluate Fin.elim0 w (F p)) (funext fun i => (hB _).symm)

/-- **The first derivative in a frame**, `[∇F]_{l,K} = e_l [F]_K - ρ_l^a_{K j} [F]_{K[j ↦ a]}`. -/
theorem entry_derivative [Fintype κ] {ρ : κ → κ → κ → M → ℝ}
    (hρ : ∀ l i p, hg.vectorDerivative (e i) p (e l p) = ∑ a, ρ l a i p • e a p)
    (hF : Coarea.RegularTensor I b ∞ F) (he : ∀ i, SmoothField I (e i)) (l : κ)
    (K : Fin q → κ) (p : M) :
    entry e (Cap.derivative ha hg hF) (Fin.cons l K) p = D I (e l) (entry e F K) p -
      ∑ j, ∑ a, ρ l a (K j) p * entry e F (update K j a) p := by
  letI := tangent_finite I p
  have h := along_value ha hg (Cap.chosen ha hg hF p) (e l) (X := fun i => e (K i))
    fun i => he (K i)
  rw [Cap.along,value_insert,Cap.localDerivative_global ha hg hF] at h
  have hK : (fun i => e ((Fin.cons l K : Fin (q+1) → κ) i) p) =
      (Fin.cons (e l p) fun i => e (K i) p : Fin (q+1) → TangentSpace I p) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [entry,hK,h]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [hρ]
  have hu (v : TangentSpace I p) : value (F p) (update (fun i => e (K i) p) j v) =
      (Tensor.covariantEquiv _ q (F p)).toLinearMap (fun i => e (K i) p) j v := by
    rw [value,← Tensor.covariant_apply]
    rfl
  rw [hu,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,← hu,smul_eq_mul]
  refine congrArg (ρ l a (K j) p * value (F p) ·) (funext fun i => ?_)
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

end Curvature.Recovery.Conversion
