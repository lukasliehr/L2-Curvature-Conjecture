import Curvature.Einstein.EndWaves.Transfer.Coefficients
import Curvature.Einstein.State.Product.Basic

/-!
# Continuity of the multiplier error

In Lemma 27.40 the error uses a single Euclidean length on the pair
(U, DU). The derivative of the multiplier is measured by its Euclidean
differential norm. Zero derivatives are allowed everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator BoundedContinuousFunction
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis Hs classicalGradient)
open Iteration (Domain L2Path BCPath size)
open Reduction (State)

abbrev Pair := WithLp 2 (State × StateEquation.Gradient)

private def insert (j : Fin 3) : State →L[ℝ] StateEquation.Gradient :=
  LinearMap.toContinuousLinearMap {
    toFun := PiLp.single 2 (β := fun _ : Fin 3 => State) j
    map_add' := by
      intro u v
      ext1 k
      simp only [PiLp.single_apply,PiLp.add_apply]
      split <;> simp
    map_smul' := by
      intro c u
      ext1 k
      simp only [PiLp.single_apply,PiLp.smul_apply,RingHom.id_apply]
      split <;> simp }

def inject (i : Fin 4) : State →L[ℝ] Pair :=
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ State StateEquation.Gradient).symm.toContinuousLinearMap
  Fin.cases (L.comp (ContinuousLinearMap.inl ℝ _ _))
    (fun j => L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (insert j))) i

def component (g : X → Sym 4) (i : Fin 4) (s : ℝ) (x : Domain) : State :=
  Fin.cases (stateRow g s x) (gradient g s x) i

theorem pair_formula (g : X → Sym 4) (t : ℝ) (x : Domain) :
    (∑ i, inject i (component g i t x)) = pair g t x := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ State StateEquation.Gradient).symm.toContinuousLinearMap
  let D := L.comp (ContinuousLinearMap.inr ℝ State StateEquation.Gradient)
  have he : (∑ j, insert j (gradient g t x j)) = gradient g t x := by
    refine PiLp.ext fun i => ?_
    let R := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => State) i
    change R (∑ j, insert j (gradient g t x j)) = _
    rw [map_sum,Finset.sum_eq_single i]
    · change (PiLp.single 2 (β := fun _ : Fin 3 => State) i (gradient g t x i)) i = _
      simp
    · intro j _ hj
      change (PiLp.single 2 (β := fun _ : Fin 3 => State) j (gradient g t x j)) i = _
      simp [hj.symm]
    · simp
  rw [Fin.sum_univ_succ]
  change L (stateRow g t x,0) + (∑ j, D (insert j (gradient g t x j))) = _
  rw [← map_sum,he]
  change L (stateRow g t x,0) + L (0,gradient g t x) = _
  rw [← map_add]
  simp [L,pair]

namespace Window

variable {p : Domain → ℝ} {Λ L T t : ℝ} {g : X → Sym 4} (h : Window Λ L T g)
local notation "I" => Icc (-T) T
include h

omit h in
private theorem l2_image {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (J : A →L[ℝ] Sobolev.L2Class 3 State) {u : ℝ → A} (hu : ContDiffOn ℝ 1 u I)
    {v : Iteration.Field State} (he : ∀ s ∈ I, (J (u s) : Domain → State) =ᵐ[volume] v s) :
    L2Path I 0 v :=
  ⟨J ∘ u,J.contDiff.comp_contDiffOn (hu.of_le (by norm_num)),he⟩

theorem jet_path (α : Weighted.Index) (hα : α ∈ Sobolev.indices 3 2) :
    L2Path I 0 (Iteration.jets α (stateRow g)) :=
  l2_image (Iteration.Graph.part 2 α) h.regular fun s hs =>
    Iteration.Graph.represents hα (h.state_smooth hs) (h.represents s hs)

theorem component_path (i : Fin 4) : L2Path I 0 (component g i) := by
  cases i using Fin.cases with
  | zero =>
    exact ⟨_,(Wave.physical 2).contDiff.comp_contDiffOn (h.regular.of_le (by norm_num)),
      fun s hs => h.represents s hs⟩
  | succ i =>
    have hα : Mixed.unitIndex i ∈ Sobolev.indices 3 2 := Weighted.mem_indices.mpr (by simp)
    refine (h.jet_path _ hα).congr fun s _ x => ?_
    rw [Iteration.jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit]
    rfl

theorem pair_path : L2Path I 0 (pair g) :=
  (L2Path.sum Finset.univ fun i _ => (h.component_path i).linear (inject i)).congr
    (fun t _ x => pair_formula g t x)

theorem error_path (hp : Cutoff p) : L2Path I 0 (fun s => speed p • pair g s) := by
  obtain ⟨C,hC⟩ := hp.boundD
  let a := BoundedContinuousFunction.ofNormedAddCommGroup (speed p)
    (hp.smooth.continuous_fderiv (by simp)).norm C
    (fun x => (norm_norm _).trans_le (hC x))
  have hs : BCPath I 0 (fun _ => speed p) := ⟨fun _ => a,contDiffOn_const,fun _ _ => rfl⟩
  exact h.pair_path.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hs

theorem error_cont (hp : Cutoff p) : ContinuousOn (error p g) I := by
  obtain ⟨v,hv,he⟩ := h.error_path hp
  refine hv.continuousOn.norm.congr fun s hs => ?_
  dsimp only
  rw [Lp.norm_def,eLpNorm_congr_ae (he s hs)]
  rfl

theorem error_mem (hp : Cutoff p) (ht : t ∈ I) : MemLp (speed p • pair g t) 2 := by
  obtain ⟨_,_,he⟩ := h.error_path hp
  exact (Lp.memLp _).ae_eq (he t ht)

end Window
end Curvature.Einstein.EndWaves.Transfer
