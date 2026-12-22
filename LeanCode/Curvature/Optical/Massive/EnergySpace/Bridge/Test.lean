import Curvature.Optical.Massive.EnergySpace.Face

/-!
# List-valued tests and the flat distributional derivative

On the open slab the scalar test identity yields the full
vector-test identity by finite summation over the components.
Conversely the one-column tests suffice to recover every weak
equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Bridge

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv integrable_test_smul)

variable {s : ℝ} {r : ℕ}

abbrev Tests (s : ℝ) (r : ℕ) := Fin 2 → 𝓓(openSlab s,ListSpace r)
abbrev dir (i : Fin 2) : Base := (0,axis i)
abbrev Loc {V : Type*} [NormedAddCommGroup V] (s : ℝ) (f : Base → V) :=
  LocallyIntegrableOn f (openSlab s) volume

local notation "V" => ListSpace r
local notation "W" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {v : Base → ListSpace r} {w : Base → Gradient 2 (ListSpace r)}

theorem mem_loc {U : Type*} [NormedAddCommGroup U] {f : Base → U}
    (h : MemLp f 2 (slab s)) : Loc s f := by
  rw [Sharp.slab_open] at h
  exact locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable (by norm_num))

def entry (a : Word r) := EuclideanSpace.proj (𝕜 := ℝ) a

def coord (φ : 𝓓(openSlab s,V)) (a : Word r) := TestFunction.postcompCLM (entry a) φ

theorem coordD (φ : 𝓓(openSlab s,V)) (a : Word r) (i : Fin 2) (z : Base) :
    testD [dir i] (coord φ a) z = testD [dir i] φ z a := by
  rw [coord,Sobolev.testD_postcomp]
  rfl

theorem entry_loc (hv : Loc s v) (a : Word r) : Loc s (fun z => v z a) :=
  (entry a).locallyIntegrableOn_comp hv

theorem integral_test (φ : 𝓓(openSlab s,ℝ)) (hv : Loc s v) (a : Word r) :
    Integrable (fun z => φ z * v z a) (slab s) := by
  rw [Sharp.slab_open]
  exact (integrable_test_smul (entry_loc hv a) φ).integrableOn

theorem pairing_sum (u v : V) : ⟪u,v⟫_ℝ = ∑ a, u a * v a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.inner_apply,mul_comm]

theorem pair_mem (φ : 𝓓(openSlab s,V)) (hv : Loc s v) :
    Integrable (fun z => ⟪φ z,v z⟫_ℝ) (slab s) := by
  simp only [pairing_sum]
  exact integrable_finsetSum _ fun a _ => integral_test (coord φ a) hv a

theorem integral_eq (φ : 𝓓(openSlab s,V)) (i : Fin 2)
    {g : Base → V} (h : HasWeakDeriv volume (openSlab s) [dir i] v g) :
    (∫ z, ⟪φ z,g z⟫_ℝ ∂slab s) = -∫ z, ⟪testD [dir i] φ z,v z⟫_ℝ ∂slab s := by
  simp only [pairing_sum]
  rw [integral_finsetSum,integral_finsetSum,← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have he := (h.postcomp (entry a)).equation (coord φ a)
    rw [← Sobolev.test_integral_eq (coord φ a),
      ← Sobolev.test_integral_eq (testD [dir i] (coord φ a)),← Sharp.slab_open] at he
    simp only [List.length_singleton,pow_one,neg_one_smul,coordD] at he
    exact he
  · intro a _
    exact integral_test (coord (testD [dir i] φ) a) h.source a
  intro a _
  exact integral_test (coord φ a) h.target a

def pairing (T : Tests s r) (v : Base → V) (w : Base → W) (z : Base) :=
  ∑ i, (⟪T i z,w z i⟫_ℝ + ⟪testD [dir i] (T i) z,v z⟫_ℝ)

theorem pairing_mem (T : Tests s r) (hv : Loc s v)
    (hw : ∀ i, Loc s (fun z => w z i)) : Integrable (pairing T v w) (slab s) :=
  integrable_finsetSum _ fun i _ =>
    (pair_mem (T i) (hw i)).add (pair_mem (testD [dir i] (T i)) hv)

theorem pairing_zero (T : Tests s r)
    (hw : ∀ i, HasWeakDeriv volume (openSlab s) [dir i] v (fun z => w z i)) :
    (∫ z, pairing T v w z ∂slab s) = 0 := by
  have ha (i) := pair_mem (T i) (hw i).target
  have hb (i) := pair_mem (testD [dir i] (T i)) (hw i).source
  unfold pairing
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (ha i) (hb i),integral_eq _ i (hw i),neg_add_cancel]
  exact fun i _ => (ha i).add (hb i)

end Curvature.Optical.Massive.EnergySpace.Bridge
