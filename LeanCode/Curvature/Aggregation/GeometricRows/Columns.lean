import Curvature.Aggregation.GeometricRows.Entries

/-!
# The columns of the undifferentiated coefficients

For Lemma `st:fd144-1:geometry-degrees`. With `𝒯 = S+P_k`, `S = χ-χ'` and `P_k = ΠkΠ-Π'kΠ'` the
functions `σ = Us`, `A_U` and `D_U` are sums over the five columns `S`, `P_k`, `Θ,Θ'`, `α,α'` and
`𝔞`. The difference `Π-Π' = -D⊗N^♭-N'⊗D^♭` gives one vector D in every entry of `P_k`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Angular.Assembled (PairVector)
open CapInputs
open Chart (Form)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (K Theta Twist U V Xi Z acceleration acceleration_eq alpha chi coefH coefJ
  diffN divU divU_eq divergence_U domain domain_open endo endo_pair formTrace logGrad q s sigma
  sigma_eq sinSq theta_split z zeta)
open Optical.NormalData (Event)
open Optical.PhaseSlab (projN projN_apply slice_symm tau)

/-! ### Classes of entries -/

/-- The entries of one coefficient at one angle. -/
def fieldClass (m : Fin 2) (C : CapField) : Set Entry := range (Entry.field m C)

/-- The entries of an outside factor. -/
def outsideClass (O : OutsideField) : Set Entry := range (Entry.outside O)

namespace PairPoint

variable (x : PairPoint)

/-- `s, q, h` at a point. -/
def sv : ℝ := s x.G.phase x.q x.θ x.θ'

@[inherit_doc sv] def qv : ℝ := Canonical.q x.G.phase x.q x.θ x.θ'

@[inherit_doc sv] def hv : ℝ := sinSq x.G.phase x.q x.θ x.θ'

/-- The vectors `U, V, D` at a point. -/
def Uv : Space := U x.G.phase x.q x.θ x.θ'

@[inherit_doc Uv] def Vv : Space := V x.G.phase x.q x.θ x.θ'

@[inherit_doc Uv] def Dv : Space := diffN x.G.phase x.q x.θ x.θ'

/-- The normal of one of the two angles. -/
def Nv (m : Fin 2) : Space := x.G.N x.q (x.angle m)

/-- The screen projection of one of the two angles. -/
def proj (m : Fin 2) : Space →L[ℝ] Space := projN x.G.phase x.q (x.angle m)

/-- The forms `χ`, `ΠkΠ` and `Θ` of one of the two angles. -/
def chiv (m : Fin 2) : Form Space := chi x.G.phase x.q (x.angle m)

@[inherit_doc chiv] def kv (m : Fin 2) : Form Space :=
  (x.G.slab.k x.q).bilinearComp (x.proj m) (x.proj m)

@[inherit_doc chiv] def thetav (m : Fin 2) : Form Space := Theta x.G.phase x.q (x.angle m)

/-- `α` at one of the two angles. -/
def alphav (m : Fin 2) : Space := alpha x.G.phase x.q (x.angle m)

/-- `S = χ-χ'`. -/
def S₀ : Form Space := x.chiv 0 - x.chiv 1

/-- `P_k = ΠkΠ-Π'kΠ'`. -/
def Pk : Form Space := x.kv 0 - x.kv 1

theorem proj_apply (m : Fin 2) (v : Space) :
    x.proj m v = v - x.G.slab.slice x.q v (x.Nv m) • x.Nv m := rfl

theorem theta_eq (m : Fin 2) : x.thetav m = x.chiv m + x.kv m :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    theta_split x.G.phase x.mem (mem_univ (x.angle m)) v w

/-- `𝒯 = S+P_k`. -/
theorem twist_eq : Twist x.G.phase x.q x.θ x.θ' = x.S₀ + x.Pk := by
  change x.thetav 0 - x.thetav 1 = _
  rw [theta_eq,theta_eq,S₀,Pk]
  abel

/-- `(Π-Π')v = -γ(N,v)D-γ(D,v)N'`. -/
theorem proj_difference (v : Space) : x.proj 0 v - x.proj 1 v =
    -(x.G.slab.slice x.q (x.Nv 0) v • x.Dv) - x.G.slab.slice x.q x.Dv v • x.Nv 1 := by
  have h : x.Dv = x.Nv 0 - x.Nv 1 := rfl
  rw [proj_apply,proj_apply,h,slice_symm x.G.slab x.mem v,slice_symm x.G.slab x.mem v,map_sub,
    sub_apply]
  module

/-- The telescoped form of `P_k`. -/
theorem Pk_eq (v w : Space) : x.Pk v w =
    x.G.slab.k x.q (x.proj 0 v - x.proj 1 v) (x.proj 0 w) +
      x.G.slab.k x.q (x.proj 1 v) (x.proj 0 w - x.proj 1 w) := by
  change x.G.slab.k x.q (x.proj 0 v) (x.proj 0 w) - x.G.slab.k x.q (x.proj 1 v) (x.proj 1 w) = _
  rw [map_sub,map_sub,sub_apply]
  ring

end PairPoint

/-! ### Expansions of the normal quantities -/

theorem normals_s (x : PairPoint) : normals.s x = x.sv := (x.product _ _).symm

theorem ex_s : Ex [] 0 PairPoint.sv := Expands.scalar_s.congr fun x => (normals_s x).symm

theorem ex_q : Ex [] (-2) PairPoint.qv :=
  Expands.scalar_q.congr fun x => congrArg (· - 1) (normals_s x).symm

theorem ex_h : Ex [] (-2) PairPoint.hv :=
  Expands.scalar_h.congr fun x => congrArg (1 - · ^ 2) (normals_s x).symm

theorem ex_q_inv : Ex [] 2 fun x => x.qv⁻¹ :=
  Expands.inverse_q.congr fun x => congrArg (fun r => (r - 1)⁻¹) (normals_s x).symm

theorem ex_h_inv : Ex [] 2 fun x => x.hv⁻¹ :=
  Expands.inverse_h.congr fun x => congrArg (fun r => (1 - r ^ 2)⁻¹) (normals_s x).symm

theorem vec_N (m : Fin 2) : VecEx [] 0 fun x => x.Nv m := by
  intro i
  fin_cases m
  · exact (Expands.vector .N i).congr fun x => rfl
  · exact (Expands.vector .N' i).congr fun x => rfl

theorem vec_D : VecEx [] (-1) PairPoint.Dv := fun i =>
  (Expands.vector .D i).congr fun x => x.coord_sub _ _ i

theorem vec_U : VecEx [] (-1) PairPoint.Uv := fun i => (Expands.vector .U i).congr fun x => by
  refine (x.coord_sub _ _ i).trans ?_
  rw [x.coord_smul]
  exact congrArg (fun r => _ - r * _) (normals_s x).symm

theorem vec_V : VecEx [] (-1) PairPoint.Vv := fun i => (Expands.vector .V i).congr fun x => by
  refine (x.coord_sub _ _ i).trans ?_
  rw [x.coord_smul]
  exact congrArg (fun r => _ - r * _) (normals_s x).symm

theorem vec_frame (i : Fin 3) : VecEx [] 0 fun x => x.frame i := fun j =>
  (Expands.const (if i = j then 1 else 0)).congr fun x => x.coord_frame i j

/-- Projections do not change the degree. -/
theorem VecEx.proj {c : List (Set Entry)} {d : ℤ} {X : PairPoint → Space} (hX : VecEx c d X)
    (m : Fin 2) : VecEx c d fun x => x.proj m (X x) := by
  refine hX.sub fun i => (((vec_N m i).mul (hX.product (vec_N m))).le ?_).congr fun x => ?_
  · rw [zero_add,zero_add]
  · exact (x.coord_smul _ _ i).trans (mul_comm _ _)

/-! ### Expansions of the coefficients -/

theorem form_chi (m : Fin 2) : FormEx [fieldClass m .chi] 0 fun x => x.chiv m := fun i j =>
  (Expands.entry (Entry.field m .chi ![i,j]) (mem_range_self _)).congr fun _ => rfl

theorem form_k : FormEx [outsideClass .k] 0 fun x => x.G.slab.k x.q := fun i j =>
  (Expands.entry (Entry.outside .k ![i,j]) (mem_range_self _)).congr fun _ => rfl

theorem vec_alpha (m : Fin 2) : VecEx [fieldClass m .alpha] 0 fun x => x.alphav m := fun i =>
  (Expands.entry (Entry.field m .alpha ![i]) (mem_range_self _)).congr fun x =>
    (x.coord_eq _ i).symm

theorem vec_acc : VecEx [outsideClass .acc] 0 fun x => logGrad x.G.slab x.q := fun i =>
  (Expands.entry (Entry.outside .acc ![i]) (mem_range_self _)).congr fun x =>
    (x.coord_eq _ i).symm

theorem lin_zeta (m : Fin 2) :
    LinEx [fieldClass m .zeta] 0 fun x => zeta x.G.phase x.q (x.angle m) := fun i =>
  (Expands.entry (Entry.field m .zeta ![i]) (mem_range_self _)).congr fun _ => rfl

theorem ex_tau : Ex [fieldClass 0 .tau] 0 fun x => tau x.G.phase x.q x.θ :=
  (Expands.entry (Entry.field 0 .tau ![]) (mem_range_self _)).congr fun _ => rfl

theorem form_kv (m : Fin 2) : FormEx [outsideClass .k] 0 fun x => x.kv m := fun i j =>
  ((form_k.value ((vec_frame i).proj m) ((vec_frame j).proj m)).le (by norm_num)).congr
    fun _ => rfl

/-- Every entry of `P_k` contains a component of D. -/
theorem form_Pk : FormEx [outsideClass .k] (-1) PairPoint.Pk := by
  have h (i : Fin 3) : VecEx [] (-1) fun x => x.proj 0 (x.frame i) - x.proj 1 (x.frame i) := by
    intro j
    have h₁ := ((vec_D j).mul ((vec_frame i).product (vec_N 0))).neg
    have h₂ := (vec_N 1 j).mul ((vec_frame i).product vec_D)
    refine ((h₁.le (by norm_num)).sub (h₂.le (by norm_num))).congr fun x => ?_
    change x.coord (x.proj 0 (x.frame i) - x.proj 1 (x.frame i)) j = _
    rw [x.proj_difference,x.coord_sub,← neg_smul,x.coord_smul,x.coord_smul,
      slice_symm x.G.slab x.mem (x.Nv 0),slice_symm x.G.slab x.mem x.Dv]
    ring
  intro i j
  have h₁ := (form_k.value (h i) ((vec_frame j).proj 0)).le (d' := -1) (by norm_num)
  have h₂ := (form_k.value ((vec_frame i).proj 1) (h j)).le (d' := -1) (by norm_num)
  exact (h₁.add h₂).congr fun x => x.Pk_eq _ _

end Curvature.Aggregation.GeometricRows
