import Curvature.Einstein.Frozen.Coefficients

/-!
# The five rows of the Euclidean state

For `st:einstein-a:frozen-system` the real index is the fibre component
within the selected row. The bundled packing and projection maps are
continuous linear, hence they also act on smooth fields and L² classes.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Operator Point)

variable {q : ℕ}

def pack (u v : Eucl q) (w : Fin 3 → Eucl q) : State q :=
  WithLp.toLp 2 fun i =>
    let k := (finProdFinEquiv.symm i).2
    coords (u k) (v k) (fun j => w j k) (finProdFinEquiv.symm i).1

def source (f : Eucl q) : State q := pack 0 (-f) 0

def component (i : Fin 5) : State q →L[ℝ] Eucl q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => WithLp.toLp 2 (fun k => U (index i k))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem pack_apply (u v : Eucl q) (w : Fin 3 → Eucl q) (i : Fin 5) (k : Fin q) :
    pack u v w (index i k) = coords (u k) (v k) (fun j => w j k) i := by
  simp only [pack,index,WithLp.ofLp_toLp,Equiv.symm_apply_apply]

theorem column_pack (u v : Eucl q) (w : Fin 3 → Eucl q) (k : Fin q) :
    (column (pack u v w) k).ofLp = coords (u k) (v k) (fun j => w j k) :=
  funext fun _ => pack_apply ..

@[simp] theorem component_u (u v : Eucl q) (w : Fin 3 → Eucl q) : component 0 (pack u v w) = u := by
  ext k
  exact pack_apply u v w 0 k

@[simp] theorem component_v (u v : Eucl q) (w : Fin 3 → Eucl q) : component 1 (pack u v w) = v := by
  ext k
  exact pack_apply u v w 1 k

@[simp] theorem component_w (u v : Eucl q) (w : Fin 3 → Eucl q) (j : Fin 3) :
    component j.succ.succ (pack u v w) = w j := by
  ext k
  exact pack_apply u v w j.succ.succ k

theorem pack_eta (U : State q) : pack (component 0 U) (component 1 U)
    (fun j => component j.succ.succ U) = U := by
  apply state_ext
  intro i k
  rw [pack_apply]
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem pack_eq_iff {u v u' v' : Eucl q} {w w' : Fin 3 → Eucl q} :
    pack u v w = pack u' v' w' ↔ u = u' ∧ v = v' ∧ w = w' := by
  refine ⟨fun h => ⟨?_,?_,?_⟩,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  · simpa only [component_u] using congrArg (component 0) h
  · simpa only [component_v] using congrArg (component 1) h
  · exact funext fun j => by simpa only [component_w] using congrArg (component j.succ.succ) h

theorem pack_add (u v : Eucl q) (w : Fin 3 → Eucl q) (a b : Eucl q) (y : Fin 3 → Eucl q) :
    pack u v w + pack a b y = pack (u+a) (v+b) (w+y) := by
  conv_lhs => rw [← pack_eta (pack u v w + pack a b y)]
  simp
  rfl

theorem pack_smul (c : ℝ) (u v : Eucl q) (w : Fin 3 → Eucl q) :
    c • pack u v w = pack (c • u) (c • v) (c • w) := by
  conv_lhs => rw [← pack_eta (c • pack u v w)]
  simp
  rfl

def packL (q : ℕ) : (Eucl q × Eucl q × (Fin 3 → Eucl q)) →L[ℝ] State q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => pack p.1 p.2.1 p.2.2
    map_add' := fun _ _ => (pack_add ..).symm
    map_smul' := fun _ _ => (pack_smul ..).symm }

theorem pack_sum {ι : Type*} [Fintype ι] (u v : ι → Eucl q) (w : ι → Fin 3 → Eucl q) :
    ∑ i, pack (u i) (v i) (w i) = pack (∑ i, u i) (∑ i, v i) (fun j => ∑ i, w i j) := by
  rw [← pack_eta (∑ i, pack (u i) (v i) (w i))]
  simp only [map_sum,component_u,component_v,component_w]

theorem sum_apply {ι : Type*} [Fintype ι] (f : ι → Eucl q) (k : Fin q) :
    (∑ i, f i) k = ∑ i, f i k := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) f _

def matAct (C : Mat 3) (w : Fin 3 → Eucl q) (j : Fin 3) : Eucl q :=
  ∑ k, C j k • w k

theorem matAct_apply (C : Mat 3) (w : Fin 3 → Eucl q) (j : Fin 3) (k : Fin q) :
    matAct C w j k = (C *ᵥ fun l => w l k) j := by
  rw [matAct,sum_apply]
  rfl

theorem A₀_pack (z : Mat 4) (u v : Eucl q) (w : Fin 3 → Eucl q) :
    A₀ q z (pack u v w) = pack u (-(z⁻¹ 0 0) • v) (matAct (spatial z⁻¹) w) := by
  apply state_ext
  intro i k
  have he := congrArg WithLp.ofLp (column_tensor (scalarA₀ z) (pack u v w) k)
  rw [Matrix.toLpLin_apply,WithLp.ofLp_toLp,column_pack,scalarA₀_mulVec] at he
  rw [pack_apply]
  simp only [matAct_apply]
  exact congrFun he i

theorem A_pack (z : Mat 4) (j : Fin 3) (u v : Eucl q) (w : Fin 3 → Eucl q) :
    A q z j (pack u v w) = pack 0
      ((-2 * row z⁻¹ j) • v - matAct (spatial z⁻¹) w j)
      (fun l => -(spatial z⁻¹ j l) • v) := by
  apply state_ext
  intro i k
  have he := congrArg WithLp.ofLp (column_tensor (scalarA z j) (pack u v w) k)
  rw [Matrix.toLpLin_apply,WithLp.ofLp_toLp,column_pack,scalarA_mulVec] at he
  rw [pack_apply]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,matAct_apply,PiLp.zero_apply]
  refine (congrFun he i).trans ?_
  have h : (-v k) • spatial z⁻¹ j = (fun l => -(spatial z⁻¹ j l) * v k) := by
    funext l
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,neg_mul,mul_neg]
  rw [h]

theorem B_pack (u v : Eucl q) (w : Fin 3 → Eucl q) :
    B q (pack u v w) = pack (-v) 0 0 := by
  apply state_ext
  intro i k
  have he := congrArg WithLp.ofLp (column_tensor scalarB (pack u v w) k)
  rw [Matrix.toLpLin_apply,WithLp.ofLp_toLp,column_pack,scalarB_mulVec] at he
  rw [pack_apply]
  exact congrFun he i

end Curvature.Einstein.Frozen
