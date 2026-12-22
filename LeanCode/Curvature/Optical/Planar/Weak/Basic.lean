import Curvature.Optical.Planar.Basic
import Curvature.Measure.Mollifier.Product
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Weak derivatives of planar tensor fields

For `st:planar:setting` use real compact tests in the open slab or
on a fixed plane. The correction contains one positive matrix action
per upper slot and one negative transposed action per lower slot.
The new spatial direction is the first lower slot.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X openSlab slab)
open Sharp.Frame (basis Word SlabField)
open Heat.Plane (Comparable)
open Sobolev (HasWeakDeriv)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

variable {p q : ℕ}

def action (Γ : Mat) (p q : ℕ) : Module.End ℝ (Tensor X p q) where
  toFun F := (Tensor.components basis p q).symm fun ij =>
    Tensor.covar Γ (Sharp.Frame.Spatial.array basis F) 0 ij.1 ij.2
  map_add' F G := by
    apply (Tensor.components basis p q).injective
    funext ij
    simp only [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply,Tensor.covar_apply,
      Sharp.Frame.Spatial.array,Matrix.of_apply,Matrix.zero_apply,zero_add,mul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' t F := by
    apply (Tensor.components basis p q).injective
    funext ij
    simp only [map_smul,LinearEquiv.apply_symm_apply,Pi.smul_apply,Tensor.covar_apply,
      Sharp.Frame.Spatial.array,Matrix.of_apply,Matrix.zero_apply,zero_add,smul_eq_mul,
      RingHom.id_apply,mul_sub,Finset.mul_sum,mul_left_comm t]

theorem action_apply (Γ : Mat) (F : Tensor X p q) (i : Word p) (j : Word q) :
    Tensor.components basis p q (action Γ p q F) (i,j) =
      (∑ l, ∑ k, Γ (i l) k * Tensor.components basis p q F (Function.update i l k,j)) -
      ∑ l, ∑ k, Γ k (j l) * Tensor.components basis p q F (i,Function.update j l k) := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.apply_symm_apply,
    Tensor.covar_apply,Sharp.Frame.Spatial.array,Matrix.zero_apply,Matrix.of_apply,zero_add]

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] {μ : Measure V} {Ω : Opens V} {w : V} {Γ : V → Mat}
    {F G G' : V → Tensor X p q}

def LocallyIntegrableField (μ : Measure V) (Ω : Opens V) (F : V → Tensor X p q) :=
  ∀ i j, LocallyIntegrableOn (fun z => Tensor.components basis p q (F z) (i,j)) Ω μ

def WeakDirection (μ : Measure V) (Ω : Opens V) (w : V) (Γ : V → Mat)
    (F G : V → Tensor X p q) : Prop :=
  ∀ i j, HasWeakDeriv μ Ω [w] (fun z => Tensor.components basis p q (F z) (i,j))
    (fun z => Tensor.components basis p q (G z - action (Γ z) p q (F z)) (i,j))

theorem WeakDirection.source (h : WeakDirection μ Ω w Γ F G) :
    LocallyIntegrableField μ Ω F := fun _ _ => (h _ _).source

theorem WeakDirection.unique [BorelSpace V] [FiniteDimensional ℝ V]
    (h : WeakDirection μ Ω w Γ F G) (h' : WeakDirection μ Ω w Γ F G') :
    G =ᵐ[μ.restrict Ω] G' := by
  have he := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (h i j).unique (h' i j)
  filter_upwards [he] with z hz
  refine sub_left_injective (show G z - action (Γ z) p q (F z) = G' z - action (Γ z) p q (F z) from ?_)
  apply (Tensor.components basis p q).injective
  exact funext fun ij => hz ij.1 ij.2

variable [OpensMeasurableSpace V] [FiniteDimensional ℝ V]

omit [OpensMeasurableSpace V] in
private theorem local_sum {ι : Type*} [Fintype ι] {u : ι → V → ℝ}
    (hu : ∀ i, LocallyIntegrableOn (u i) Ω μ) :
    LocallyIntegrableOn (fun z => ∑ i, u i z) Ω μ := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  exact fun K hK hk => integrable_finsetSum _ fun i _ =>
    (hu i).integrableOn_compact_subset hK hk

theorem LocallyIntegrableField.action (hF : LocallyIntegrableField μ Ω F)
    (hΓ : ∀ i j, ContinuousOn (fun z => Γ z i j) Ω) :
    LocallyIntegrableField μ Ω (fun z => Planar.action (Γ z) p q (F z)) := by
  intro i j
  simp only [action_apply]
  apply LocallyIntegrableOn.sub
  · exact local_sum fun l => local_sum fun k =>
      Sobolev.locallyIntegrableOn_smul (hF _ _) (hΓ (i l) k)
  exact local_sum fun l => local_sum fun k =>
    Sobolev.locallyIntegrableOn_smul (hF _ _) (hΓ k (j l))

theorem WeakDirection.target (h : WeakDirection μ Ω w Γ F G)
    (hΓ : ∀ i j, ContinuousOn (fun z => Γ z i j) Ω) : LocallyIntegrableField μ Ω G := by
  intro i j
  have he := (h i j).target.add (h.source.action hΓ i j)
  simpa only [map_sub,Pi.sub_apply,Pi.add_def,sub_add_cancel] using he

end

def WeakTime (T : ℝ) (B : Base → X →L[ℝ] X) (F G : SlabField p q) : Prop :=
  WeakDirection volume (openSlab T) (1,0) (fun z => Tensor.frameMatrix basis (B z)) F G

def WeakSpace {K : ℝ} (T : ℝ) (P : ℝ → Comparable K) (F : SlabField p q)
    (G : SlabField p (q+1)) : Prop :=
  ∀ i : Fin 2, WeakDirection volume (openSlab T) (0,basis i)
    (fun z => Sharp.Frame.Spatial.gamma (P z.1) z.2 (basis i)) F
    (fun z => Tensor.insert 0 (basis i) (G z))

def WeakLeaf {K : ℝ} (P : Comparable K) (F : X → Tensor X p q) (G : X → Tensor X p (q+1)) :
    Prop :=
  ∀ i : Fin 2, WeakDirection volume ⊤ (basis i)
    (fun x => Sharp.Frame.Spatial.gamma P x (basis i)) F
    (fun x => Tensor.insert 0 (basis i) (G x))

theorem WeakTime.unique {T : ℝ} {B : Base → X →L[ℝ] X} {F G G' : SlabField p q}
    (h : WeakTime T B F G) (h' : WeakTime T B F G') : G =ᵐ[slab T] G' := by
  rw [Sharp.slab_open]
  exact WeakDirection.unique h h'

theorem WeakSpace.unique {K T : ℝ} {P : ℝ → Comparable K} {F : SlabField p q}
    {G G' : SlabField p (q+1)} (h : WeakSpace T P F G) (h' : WeakSpace T P F G') :
    G =ᵐ[slab T] G' := by
  rw [Sharp.slab_open]
  have he := ae_all_iff.mpr fun i => (h i).unique (h' i)
  filter_upwards [he] with z hz
  apply (Tensor.components basis p (q+1)).injective
  funext ij
  have hv := congrArg (fun U => Tensor.components basis p q U (ij.1,Fin.tail ij.2)) (hz (ij.2 0))
  simpa only [Tensor.insert_basis,Fin.cons_self_tail] using hv

end Curvature.Optical.Planar
