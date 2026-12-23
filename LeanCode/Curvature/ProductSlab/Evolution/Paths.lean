import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Evolution maps of a linear family of paths

For `st:restart:completed-wave:evolution` (3). Consider a linear space of continuous paths over a
compact set of times in which every value is attained at every time and the value at one time bounds
the whole path. The maps between the values at two times are bounded isomorphisms with the
composition law. They are strongly continuous in both times, since the path with the value z at the
time s depends continuously on s in the uniform norm.
-/

open Filter Topology
noncomputable section

namespace Curvature.ProductSlab

variable {J X Y : Type*} [TopologicalSpace J] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {C C' : ℝ}

/-- Bounded isomorphisms `U(t,s)` with a uniform bound and the composition law, which are strongly
continuous in both times. -/
structure IsEvolution (U : J → J → X ≃L[ℂ] X) (C : ℝ) : Prop where
  bound : ∀ t s, ‖(U t s : X →L[ℂ] X)‖ ≤ C
  self : ∀ t, U t t = 1
  comp : ∀ t q s, U t q * U q s = U t s
  symm : ∀ t s, (U t s).symm = U s t
  continuous : ∀ z, Continuous fun p : J × J => U p.1 p.2 z

/-- The paths in X whose images under T belong to a linear space of paths in Y. -/
def pathComap (T : X →L[ℂ] Y) (Q : Submodule ℂ C(J, Y)) : Submodule ℂ C(J, X) :=
  Q.comap (T.compLeftContinuous ℂ J).toLinearMap

theorem mem_pathComap {T : X →L[ℂ] Y} {Q : Submodule ℂ C(J, Y)} {y : C(J, X)} :
    y ∈ pathComap T Q ↔ (T : C(X, Y)).comp y ∈ Q := .rfl

namespace IsEvolution

variable {U : J → J → X ≃L[ℂ] X} (h : IsEvolution U C)
include h

theorem self_apply (t : J) (z : X) : U t t z = z := by
  rw [h.self]
  rfl

theorem comp_apply (t q s : J) (z : X) : U t q (U q s z) = U t s z := by
  rw [← h.comp t q s]
  rfl

theorem norm_apply_le (t s : J) (z : X) : ‖U t s z‖ ≤ C * ‖z‖ :=
  (U t s : X →L[ℂ] X).le_of_opNorm_le (h.bound t s) z

end IsEvolution

variable [CompactSpace J]

/-- A linear space of paths in which every value is attained at every time and bounds the path. -/
structure Determined (P : Submodule ℂ C(J, X)) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  attained : ∀ s z, ∃ y ∈ P, y s = z
  bound : ∀ y ∈ P, ∀ s, ‖y‖ ≤ C * ‖y s‖

namespace Determined

variable {P : Submodule ℂ C(J, X)} (h : Determined P C) (t q s : J) (z z' : X)
include h

/-- Two paths of the family with the same value at one time coincide. -/
theorem unique {y y' : C(J, X)} (hy : y ∈ P) (hy' : y' ∈ P) {s : J} (hs : y s = y' s) :
    y = y' := by
  have h₁ := h.bound _ (P.sub_mem hy hy') s
  rw [ContinuousMap.sub_apply,hs,sub_self,norm_zero,mul_zero] at h₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h₁)

/-- The path with the value z at the time s. -/
def path : C(J, X) := (h.attained s z).choose

theorem path_mem : h.path s z ∈ P := (h.attained s z).choose_spec.1

theorem path_self : h.path s z s = z := (h.attained s z).choose_spec.2

theorem path_eq {y : C(J, X)} (hy : y ∈ P) : h.path s (y s) = y :=
  h.unique (h.path_mem s _) hy (h.path_self s _)

theorem path_add : h.path s (z + z') = h.path s z + h.path s z' :=
  h.unique (h.path_mem s _) (P.add_mem (h.path_mem s z) (h.path_mem s z')) (s := s)
    (by rw [ContinuousMap.add_apply,path_self,path_self,path_self])

theorem path_smul (c : ℂ) : h.path s (c • z) = c • h.path s z :=
  h.unique (h.path_mem s _) (P.smul_mem c (h.path_mem s z)) (s := s)
    (by rw [ContinuousMap.smul_apply,path_self,path_self])

theorem path_sub : h.path s (z - z') = h.path s z - h.path s z' :=
  h.unique (h.path_mem s _) (P.sub_mem (h.path_mem s z) (h.path_mem s z')) (s := s)
    (by rw [ContinuousMap.sub_apply,path_self,path_self,path_self])

theorem path_norm : ‖h.path s z‖ ≤ C * ‖z‖ := by
  have h₁ := h.bound _ (h.path_mem s z) s
  rwa [h.path_self] at h₁

/-- The path depends continuously on the time at which its value is prescribed. -/
theorem path_continuous : Continuous fun s => h.path s z := by
  refine continuous_iff_continuousAt.mpr fun s₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h₁ : Tendsto (fun s => C * ‖z - h.path s₀ z s‖) (𝓝 s₀) (𝓝 0) := by
    have h₂ := ((continuous_const.sub (h.path s₀ z).continuous).norm.const_mul C).tendsto
      (x := s₀) (f := fun s => C * ‖z - h.path s₀ z s‖)
    rwa [h.path_self,sub_self,norm_zero,mul_zero] at h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h₁
  have h₃ := h.path_norm s (z - h.path s₀ z s)
  rwa [h.path_sub,h.path_eq s (h.path_mem s₀ z)] at h₃

/-- The value at the time t as a bounded linear map of the value at the time s. -/
def transfer : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun z => h.path s z t
      map_add' := fun z z' => congrArg (fun y : C(J, X) => y t) (h.path_add s z z')
      map_smul' := fun c z => congrArg (fun y : C(J, X) => y t) (h.path_smul s z c) }
    C fun z => ((h.path s z).norm_coe_le_norm t).trans (h.path_norm s z)

theorem transfer_comp : h.transfer t q (h.transfer q s z) = h.transfer t s z :=
  congrArg (fun y : C(J, X) => y t) (h.path_eq q (h.path_mem s z))

/-- The isomorphism `U(t,s)` between the values at the times s and t. -/
def evolution : X ≃L[ℂ] X :=
  .equivOfInverse (h.transfer t s) (h.transfer s t)
    (fun z => (h.transfer_comp s t s z).trans (h.path_self s z))
    fun z => (h.transfer_comp t s t z).trans (h.path_self t z)

theorem evolution_apply : h.evolution t s z = h.path s z t := rfl

theorem evolution_value {y : C(J, X)} (hy : y ∈ P) : h.evolution t s (y s) = y t :=
  congrArg (fun y : C(J, X) => y t) (h.path_eq s hy)

/-- The path with the value z at s is `U(·,s)z`, and it is the only one. -/
theorem mem_iff (y : C(J, X)) : y ∈ P ∧ y s = z ↔ ∀ t, y t = h.evolution t s z := by
  constructor
  · rintro ⟨hy,rfl⟩ t
    exact (h.evolution_value t s hy).symm
  · intro hy
    obtain rfl : y = h.path s z := ContinuousMap.ext hy
    exact ⟨h.path_mem s z,h.path_self s z⟩

theorem isEvolution : IsEvolution h.evolution C where
  bound t s := ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun z =>
    ((h.path s z).norm_coe_le_norm t).trans (h.path_norm s z)
  self t := ContinuousLinearEquiv.ext (funext fun z => h.path_self t z)
  comp t q s := ContinuousLinearEquiv.ext (funext fun z => h.transfer_comp t q s z)
  symm _ _ := rfl
  continuous z := ((h.path_continuous z).comp continuous_snd).eval continuous_fst

/-- Bounded linear maps which map the paths of one family to those of another one intertwine the
two evolutions. -/
theorem map_evolution {Q : Submodule ℂ C(J, Y)} (h' : Determined Q C') (T : X →L[ℂ] Y)
    (hT : P ≤ pathComap T Q) : T (h.evolution t s z) = h'.evolution t s (T z) := by
  have h₁ := h'.evolution_value t s (mem_pathComap.mp (hT (h.path_mem s z)))
  change h'.evolution t s (T (h.path s z s)) = T (h.path s z t) at h₁
  rw [h.path_self] at h₁
  exact h₁.symm

end Determined

/-- Two families of paths whose common values form a space with the sum of the two norms. If paths
with a common value at one time have common values at all times, the paths of these values are
determined, with the larger one of the two constants. -/
theorem Determined.pair {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Q : Submodule ℂ C(J, Y)} {R : Submodule ℂ C(J, Z)} (h : Determined Q C) (h' : Determined R C')
    (T : X →L[ℂ] Y) (T' : X →L[ℂ] Z) (hn : ∀ x, ‖x‖ = ‖T x‖ + ‖T' x‖)
    (hp : ∀ y ∈ Q, ∀ v ∈ R, ∀ s x, y s = T x → v s = T' x →
      ∃ u : C(J, X), ∀ t, T (u t) = y t ∧ T' (u t) = v t) :
    Determined (pathComap T Q ⊓ pathComap T' R) (max C C') where
  nonneg := h.nonneg.trans (le_max_left _ _)
  attained s x := by
    obtain ⟨y,hy,hs⟩ := h.attained s (T x)
    obtain ⟨v,hv,hs'⟩ := h'.attained s (T' x)
    obtain ⟨u,hu⟩ := hp y hy v hv s x hs hs'
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · have e : (T : C(X, Y)).comp u = y := ContinuousMap.ext fun t => (hu t).1
      exact mem_pathComap.mpr (e ▸ hy)
    · have e : (T' : C(X, Z)).comp u = v := ContinuousMap.ext fun t => (hu t).2
      exact mem_pathComap.mpr (e ▸ hv)
    · have h₁ := hn (u s - x)
      rw [map_sub,map_sub,(hu s).1,(hu s).2,hs,hs',sub_self,sub_self,norm_zero,norm_zero,
        add_zero] at h₁
      exact sub_eq_zero.mp (norm_eq_zero.mp h₁)
  bound u hu s := by
    have hC : 0 ≤ max C C' := h.nonneg.trans (le_max_left _ _)
    refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr fun t => ?_
    have h₁ := (ContinuousMap.norm_coe_le_norm _ t).trans (h.bound _ (mem_pathComap.mp hu.1) s)
    have h₂ := (ContinuousMap.norm_coe_le_norm _ t).trans (h'.bound _ (mem_pathComap.mp hu.2) s)
    rw [hn,hn,mul_add]
    exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end Curvature.ProductSlab
