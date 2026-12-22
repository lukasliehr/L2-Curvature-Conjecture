import Curvature.Optical.Massive.Data.Basic

/-!
# Projection after adjoining a covector slot

Append a covector to every mixed tensor, leaving the old word
unchanged. Decomposing the connection into the old terms and
the extra covector term proves that projecting the old slots in
each column is still parallel.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace Word components)

namespace Slot

variable {ι : Type*} [Fintype ι] {K : ℝ} (L : Leaf K)

def last (r : ℕ) (i : Fin 2) : ListSpace (r+1) →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun w => u (Fin.snoc w i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {r : ℕ}

theorem last_apply (i : Fin 2) (u : ListSpace (r+1)) (w : Word r) :
    last r i u w = u (Fin.snoc w i) := rfl

theorem last_inner (u v : ListSpace (r+1)) :
    ⟪u,v⟫_ℝ = ∑ i : Fin 2, ⟪last r i u,last r i v⟫_ℝ := by
  rw [PiLp.inner_apply,← (Fin.snocEquiv (fun _ : Fin (r+1) => Fin 2)).sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by rw [PiLp.inner_apply]; rfl

theorem last_action (B : Fin 2 → Fin 2 → ℝ) (u : ListSpace (r+1)) (i : Fin 2) :
    last r i (Sharp.Frame.Slot.action B u) =
      Sharp.Frame.Slot.action B (last r i u) + ∑ j, B j i • last r j u := by
  apply PiLp.ext
  intro w
  rw [last_apply,Sharp.Frame.Slot.action_apply,Fin.sum_univ_castSucc,PiLp.add_apply,
    Sharp.Frame.Slot.action_apply]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.update_snoc_last,← Fin.snoc_update,last_apply,
    Fin.sum_univ_two,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem last_derivative {u : X → ListSpace (r+1)} (hu : ContDiff ℝ ∞ u) (x v : X) (i : Fin 2) :
    last r i (L.derivative u x v) =
      L.derivative (fun y => last r i (u y)) x v - ∑ j, L.omega x v j i • last r j (u x) := by
  have hd := ((last r i).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [L.derivative_apply,L.derivative_apply,map_sub,Sharp.Frame.Leaf.correction,
    Sharp.Frame.Leaf.correction,last_action,← Function.comp_def (f := last r i) (g := u),
    hd,ContinuousLinearMap.comp_apply,sub_add_eq_sub_sub]

variable (p q : ι → ℕ)

abbrev more (q : ι → ℕ) (b : ι) := q b + 1

def col (i : Fin 2) : Ambient p (more q) →L[ℝ] Ambient p q :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun b => last (p b + q b) i (u b)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem col_apply (i : Fin 2) (u : Ambient p (more q)) (b : ι) (w : Word (p b+q b)) :
    col p q i u b w = u b (Fin.snoc w i) := rfl

theorem col_inner (u v : Ambient p (more q)) :
    ⟪u,v⟫_ℝ = ∑ i : Fin 2, ⟪col p q i u,col p q i v⟫_ℝ := by
  simp only [PiLp.inner_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by
    simpa only [PiLp.inner_apply] using! (last_inner (r := p b+q b) (u b) (v b))

theorem col_ext {u v : Ambient p (more q)} (he : ∀ i, col p q i u = col p q i v) : u = v := by
  apply PiLp.ext
  intro b
  apply PiLp.ext
  intro w
  obtain ⟨⟨i,a⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (p b+q b+1) => Fin 2)).surjective w
  exact congrArg (fun z : Ambient p q => z b a) (he i)

theorem col_derivative {u : X → Ambient p (more q)} (hu : ContDiff ℝ ∞ u) (x v : X) (i : Fin 2) :
    col p q i (derivative L p (more q) u x v) =
      derivative L p q (fun y => col p q i (u y)) x v -
      ∑ j, L.omega x v j i • col p q j (u x) := by
  apply PiLp.ext
  intro b
  have hh := last_derivative L (r := p b + q b) ((contDiff_piLp 2).mp hu b) x v i
  simp only [Fin.sum_univ_two,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply] at hh ⊢
  exact hh

end Slot

namespace Projection
open Slot

variable {ι : Type*} [Fintype ι] {K : ℝ} {L : Leaf K} {p q : ι → ℕ} (R : Projection L p q)

def adjoinMap (x : X) : Ambient p (more q) →L[ℝ] Ambient p (more q) :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun b => WithLp.toLp 2 fun w =>
      R.P x (col p q (w (Fin.last (p b+q b))) u) b (Fin.init w)
    map_add' u v := PiLp.ext fun b => PiLp.ext fun w =>
      congrArg (fun z : Ambient p q => z b (Fin.init w))
        (map_add ((R.P x).comp (col p q (w (Fin.last (p b+q b))))) u v)
    map_smul' c u := PiLp.ext fun b => PiLp.ext fun w =>
      congrArg (fun z : Ambient p q => z b (Fin.init w))
        (map_smul ((R.P x).comp (col p q (w (Fin.last (p b+q b))))) c u) }

theorem adjoin_col (x : X) (u : Ambient p (more q)) (i : Fin 2) :
    col p q i (R.adjoinMap x u) = R.P x (col p q i u) := by
  apply PiLp.ext
  intro b
  apply PiLp.ext
  intro w
  change R.P x (col p q ((Fin.snoc w i : Word (p b+q b+1)) (Fin.last (p b+q b))) u)
    b (Fin.init (Fin.snoc w i : Word (p b+q b+1))) = _
  rw [Fin.snoc_last,Fin.init_snoc]

theorem adjoin_smooth : ContDiff ℝ ∞ R.adjoinMap := by
  refine contDiff_clm_apply_iff.mpr fun u => (contDiff_piLp 2).mpr fun b =>
    (contDiff_piLp 2).mpr fun w => ?_
  exact (contDiff_piLp 2).mp ((contDiff_piLp 2).mp
    (R.smooth.clm_apply (contDiff_const (c := col p q (w (Fin.last (p b+q b))) u))) b) (Fin.init w)

def adjoin : Projection L p (more q) where
  P := R.adjoinMap
  smooth := R.adjoin_smooth
  idem x u := col_ext p q fun i => by rw [R.adjoin_col,R.adjoin_col,R.idem]
  symm x u v := by
    rw [col_inner p q,col_inner p q u]
    exact Finset.sum_congr rfl fun i _ => by rw [R.adjoin_col,R.adjoin_col,R.symm]
  parallel u hu x v := by
    apply col_ext p q
    intro i
    rw [col_derivative L p q (R.adjoin_smooth.clm_apply hu),R.adjoin_col,
      col_derivative L p q hu,map_sub,map_sum]
    simp only [R.adjoin_col,map_smul]
    exact congrArg (· - _) (R.parallel (fun y => col p q i (u y))
      ((col p q i).contDiff.comp hu) x v)

end Projection
end Curvature.Optical.Massive
