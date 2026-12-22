import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Optical.AngularGeometry.SlabRules

/-!
# The slice and section connections on spatial slots

For (N3) of `st:geometry-scope:setting`. A field of covariant spatial tensors with values in a
fixed space of angular tensors is differentiated in each spatial slot. The derivative is taken on
the spacetime extension by projection of every slot and acts componentwise on the values. It obeys
the product rule with `∇^E` on slice fields, and `∇^P` projects every slot by `Π_N`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Lin slotAction)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- The component `l` of a spatial tensor, extended by projection of every slot to the slice. -/
def slots (S : E [×r]→L[ℝ] F) (l : F →L[ℝ] ℝ) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  (l.compContinuousMultilinearMap S).compContinuousLinearMap fun _ => .snd ℝ ℝ E

theorem slots_apply (S : E [×r]→L[ℝ] F) (l : F →L[ℝ] ℝ) (X : Fin r → ℝ × E) :
    slots S l X = l (S fun i => (X i).2) := rfl

variable [TopologicalSpace M] [ChartedSpace E M]

variable (J) in
/-- Smooth fields of spatial tensors with values in a fixed space. -/
def SmoothSlots (S : ℝ × M → E [×r]→L[ℝ] F) : Prop :=
  ∀ l : F →L[ℝ] ℝ, SmoothTensor J fun q => slots (S q) l

section Linear

variable {ι : Type*} {p : ℝ × M}

theorem repT_sum (χ : OpenPartialHomeomorph M E) (s : Finset ι) (c : ι → ℝ)
    (T : ι → ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    repT χ (fun q => ∑ i ∈ s, c i • T i q) = fun z => ∑ i ∈ s, c i • repT χ (T i) z := by
  funext z
  refine ContinuousMultilinearMap.ext fun m => ?_
  simp only [repT,pull_apply,sum_apply,smul_apply]

/-- The covariant derivative is linear over constants. -/
theorem covT_sum [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M)
    (s : Finset ι) (c : ι → ℝ) {T : ι → ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hT : ∀ i, SmoothTensor J (T i)) (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    D.covT p (fun q => ∑ i ∈ s, c i • T i q) X = ∑ i ∈ s, c i • D.covT p (T i) X := by
  let χ := preferred (E := E) p
  let z := ClosedData.coords χ p
  have hz : z ∈ region J χ := point_region hp
  have hn : region J χ ∈ 𝓝[Slab.side J.carrier E] z :=
    inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)
  have hd (i : ι) : DifferentiableWithinAt ℝ (repT χ (T i)) (Slab.side J.carrier E) z :=
    ((hT i χ (preferred_atlas p) z hz).mono_of_mem_nhdsWithin hn).differentiableWithinAt (by simp)
  have hu : UniqueDiffWithinAt ℝ (Slab.side J.carrier E) z := side_unique J E z hz.1
  change fderivWithin ℝ (repT χ _) (Slab.side J.carrier E) z X -
    slotAction (E := ℝ × E) r (D.ΓIn χ z X) (repT χ _ z) = _
  have hf : fderivWithin ℝ (fun z => ∑ i ∈ s, c i • repT χ (T i) z) (Slab.side J.carrier E) z =
      ∑ i ∈ s, c i • fderivWithin ℝ (repT χ (T i)) (Slab.side J.carrier E) z := by
    rw [fderivWithin_fun_sum hu fun i _ => (hd i).fun_const_smul (c i)]
    exact Finset.sum_congr rfl fun i _ => fderivWithin_fun_const_smul hu (hd i) (c i)
  rw [repT_sum,hf]
  simp only [sum_apply,map_sum,map_smul,smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (smul_sub _ _ _).symm

end Linear

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (D : NormalSlab J E M)

/-- The coordinates of the values. -/
def valueCoord (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin (finrank ℝ F)) : F →L[ℝ] ℝ := ((finBasis ℝ F).coord i).toContinuousLinearMap

theorem value_sum (v : F) : ∑ i, valueCoord F i v • finBasis ℝ F i = v := (finBasis ℝ F).sum_repr v

/-- The derivative `∇^E_X S` in each spatial slot. The values are differentiated componentwise. -/
def covS (p : ℝ × M) (S : ℝ × M → E [×r]→L[ℝ] F) (X : ℝ × E) : E [×r]→L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (finBasis ℝ F i)).compContinuousMultilinearMap
    ((D.covT p (fun q => slots (S q) (valueCoord F i)) X).compContinuousLinearMap
      fun _ => .inr ℝ ℝ E)

variable {D} [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℝ × M} {S : ℝ × M → E [×r]→L[ℝ] F}

/-- The connection acts componentwise on the values, which carry the angular slots. -/
theorem covS_component (hS : SmoothSlots J S) (hp : p.1 ∈ J.carrier) (X : ℝ × E) (l : F →L[ℝ] ℝ)
    (w : Fin r → E) :
    l (covS D p S X w) = D.covT p (fun q => slots (S q) l) X fun i => ((0:ℝ),w i) := by
  have he : (fun q => slots (S q) l) = fun q => ∑ i, l (finBasis ℝ F i) •
      slots (S q) (valueCoord F i) := by
    funext q
    refine ContinuousMultilinearMap.ext fun m => ?_
    simp only [sum_apply,smul_apply,slots_apply,smul_eq_mul]
    conv_lhs => rw [← value_sum (S q fun i => (m i).2),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [he,covT_sum D _ _ (fun i => hS (valueCoord F i)) hp,covS]
  simp only [sum_apply,smul_apply,map_sum,ContinuousLinearMap.compContinuousMultilinearMap_coe,
    comp_apply,ContinuousLinearMap.toSpanSingleton_apply,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem covS_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hS : SmoothSlots J S) (hp : p.1 ∈ J.carrier) (X : ℝ × E) (L : F →L[ℝ] F') :
    covS D p (fun q => L.compContinuousMultilinearMap (S q)) X =
      L.compContinuousMultilinearMap (covS D p S X) := by
  have hL : SmoothSlots J fun q => L.compContinuousMultilinearMap (S q) := fun l => hS (l.comp L)
  refine ContinuousMultilinearMap.ext fun w => ?_
  refine (finBasis ℝ F').ext_elem fun i => ?_
  exact (covS_component hL hp X (valueCoord F' i) w).trans
    (covS_component hS hp X ((valueCoord F' i).comp L) w).symm

/-- The product rule in the spatial slots, for every component of the values. -/
theorem covS_rule (hS : SmoothSlots J S) {Y : Fin r → ℝ × M → E}
    (hY : ∀ i, SmoothVector J fun q => ((0:ℝ),Y i q)) (hp : p.1 ∈ J.carrier) (X : ℝ × E)
    (l : F →L[ℝ] ℝ) :
    diff J (fun q => l (S q fun i => Y i q)) p X = l (covS D p S X fun i => Y i p) +
      ∑ i, l (S p (update (fun i => Y i p) i (covE D p (Y i) X))) := by
  have h := D.eval_rule (hS l) hY hp X
  rw [covS_component hS hp]
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  rw [slots_apply]
  refine congrArg (fun m => l (S p m)) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    rfl
  · simp only [update_of_ne hj]

section Section

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {O : Set A} (P : PositivePhase D G O)

/-- The extension of a screen tensor by projection of every spatial slot. -/
def barS (θ : A) (S : ℝ × M → E [×r]→L[ℝ] F) (q : ℝ × M) : E [×r]→L[ℝ] F :=
  (S q).compContinuousLinearMap fun _ => projN P q θ

/-- The derivative `∇^P_X S = Π_N ∇^E_X S` of a screen tensor in each spatial slot. -/
def covPS (θ : A) (p : ℝ × M) (S : ℝ × M → E [×r]→L[ℝ] F) (X : ℝ × E) : E [×r]→L[ℝ] F :=
  (covS D p (barS P θ S) X).compContinuousLinearMap fun _ => projN P p θ

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem proj_snd (hp : p.1 ∈ J.carrier) (θ : A) (X : ℝ × E) :
    P.proj p θ X = ((0:ℝ),projN P p θ X.2) := by
  have hn := (D.positive p.1 hp p.2).ne'
  have hT : P.proj p θ (D.T p) = 0 := by
    have hTT : D.metric p (D.T p) (D.T p) = -1 := by
      rw [metric_slice D]
      change -(D.n p)^2 * (D.n p)⁻¹ * (D.n p)⁻¹ + D.slice p 0 0 = -1
      rw [map_zero]
      field_simp
      simp
    have hTN : D.metric p (D.T p) (P.N p θ) = 0 := by
      rw [metric_slice D,N_eq]
      change -(D.n p)^2 * (D.n p)⁻¹ * 0 + D.slice p 0 _ = 0
      rw [map_zero]
      simp
    change D.T p + D.metric p (D.T p) (D.T p) • D.T p -
      D.metric p (D.T p) (P.N p θ) • P.N p θ = 0
    rw [hTT,hTN,zero_smul,sub_zero,neg_smul,one_smul,add_neg_cancel]
  have hX : X = (D.n p * X.1) • D.T p + ((0:ℝ),X.2) := by
    refine Prod.ext ?_ ?_
    · change X.1 = D.n p * X.1 * (D.n p)⁻¹ + 0
      field_simp
      ring
    · change X.2 = (D.n p * X.1) • (0:E) + X.2
      rw [smul_zero,zero_add]
  conv_lhs => rw [hX,map_add,map_smul,hT,smul_zero,zero_add,proj_slice]

/-- On the components, `∇^P` is the projected derivative `D^P` of the shared slab calculus. -/
theorem covPS_component {θ : A} (hS : SmoothSlots J (barS P θ S)) (hp : p.1 ∈ J.carrier)
    (X : ℝ × E) (l : F →L[ℝ] ℝ) (w : Fin r → E) :
    l (covPS P θ p S X w) = P.DP θ (fun q => slots (S q) l) p X fun i => ((0:ℝ),w i) := by
  have h := covS_component (D := D) hS hp X l fun i => projN P p θ (w i)
  have he : D.covT p (fun q => AngularGeometry.pull (P.proj q θ) (slots (S q) l)) =
      D.covT p fun q => slots (barS P θ S q) l :=
    D.covT_congr (fun q hq => ContinuousMultilinearMap.ext fun m => by
      rw [AngularGeometry.pull_apply,slots_apply,slots_apply]
      refine congrArg (fun v => l (S q v)) (funext fun i => ?_)
      exact congrArg Prod.snd (proj_snd P hq θ (m i))) hp
  change l (covS D p (barS P θ S) X fun i => projN P p θ (w i)) = _
  rw [h,PositivePhase.DP,AngularGeometry.pull_apply,he]
  refine congrArg _ (funext fun i => ?_)
  rw [proj_slice]

end Section

end Curvature.Optical.PhaseSlab
