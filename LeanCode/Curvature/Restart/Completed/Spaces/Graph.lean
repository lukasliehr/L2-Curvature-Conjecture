import Curvature.Sobolev.ComplexTests
import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.LocalTools
import Curvature.Weighted.WeakCalculus.Partial
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The spaces `E₀` and `E_*` and their intersection

Definitions and step 2 of `st:restart:completed-wave:spaces`. The space `Ḣ¹` is the project's
space of `L⁶` classes with square integrable weak gradient. The space `E_*` with weight `η` is
realized through the isometry `(v,w) ↦ (D²v,(w,ηv))` onto a closed subspace of a sum of Banach
spaces. Its elements are determined by the pair `(v,w)`. The intersection consists of the pairs
in both spaces with the sum of the two norms. All three are complete.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev Sobolev.Homogeneous

/-- `Ḣ¹(ℝ³;ℂ)`, the classes in `L⁶(dx)` with weak gradient in `L²(dx)` and the gradient norm. -/
abbrev HomOne := DotH1 ℂ ℂ

/-- The square integrable classes on `ℝ³`. -/
abbrev Square (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure (Domain 3))

/-- Square integrable arrays with two indices. -/
abbrev Hessians := Square (Gradient 3 (Gradient 3 ℂ))

/-- `E₀ = Ḣ¹ × L²` with the sum norm. -/
abbrev Energy := WithLp 1 (HomOne × Square ℂ)

/-- The norm `‖D_xv‖₂ + ‖w‖₂`. -/
theorem energy_norm (u : Energy) : ‖u‖ = ‖u.fst.gradient‖ + ‖u.snd‖ := WithLp.prod_norm_eq_of_L1 u

section Linear

/-- The weak gradient as an isometry. -/
def gradientL : HomOne →ₗᵢ[ℂ] Gradients ℂ :=
  ⟨(gradientClosure ℂ ℂ).subtype.comp (toCompletion ℂ ℂ).toLinearMap,fun _ => rfl⟩

/-- The class in `L⁶` as a bounded map. -/
def valueL : HomOne →L[ℂ] L6 ℂ :=
  (J ℂ).comp (⟨(toCompletion ℂ ℂ).toLinearMap,fun _ => rfl⟩ :
    HomOne →ₗᵢ[ℂ] Space ℂ ℂ).toContinuousLinearMap

theorem gradientL_apply (u : HomOne) : gradientL u = u.gradient := rfl

theorem valueL_apply (u : HomOne) : valueL u = u.value := DotH1.value_toCompletion u

/-- One entry of an array valued class. -/
def entry (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (i : Fin 3) :
    Square (Gradient 3 F) →L[ℂ] Square F := (PiLp.proj 2 (fun _ : Fin 3 => F) i).compLpL 2 volume

theorem entry_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (i : Fin 3)
    (f : Square (Gradient 3 F)) : entry F i f =ᵐ[volume] fun x => f x i :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-- The pairs of classes related by a fixed weak derivative form a closed set. -/
theorem isClosed_weak (vs : List (Domain 3)) :
    IsClosed {z : Square ℂ × Square ℂ | HasWeakDeriv volume ⊤ vs z.1 z.2} := by
  refine IsSeqClosed.isClosed fun z a hz ha => ?_
  have h (f : Square ℂ × Square ℂ → Square ℂ) (hf : Continuous f) :
      TendstoLocalL2 (⊤ : Opens (Domain 3)) (fun n => f (z n)) atTop (f a) :=
    .of_global (Lp.memLp _) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((hf.tendsto a).comp ha))
  exact HasWeakDeriv.closed hz (h _ continuous_fst) (h _ continuous_snd)

/-- Two classes with different exponents which represent the same function. -/
theorem isClosed_same {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsClosed {z : Lp E p μ × Lp E q μ | (z.1 : X → E) =ᵐ[μ] z.2} := by
  refine IsSeqClosed.isClosed fun z a hz ha => ?_
  have h₁ := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto a).comp ha)
  have h₂ := tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto a).comp ha)
  exact tendstoInMeasure_ae_unique (h₁.congr hz .rfl) h₂

end Linear

section Hessian

/-- `H` is the array of weak derivatives `∂_i∂_jv`. -/
def IsHessian (v : HomOne) (H : Hessians) : Prop :=
  ∀ i j, HasWeakDeriv volume ⊤ [axis i] (fun x => v.gradient x j) fun x => H x i j

variable {v v' : HomOne} {H H' : Hessians}

/-- The same condition in terms of the second order distributional derivatives of the class. -/
theorem isHessian_iff : IsHessian v H ↔
    ∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] v.value fun x => H x i j := by
  refine forall_congr' fun i => forall_congr' fun j => ⟨fun h => ?_,fun h => ?_⟩
  · exact ((v.weak.2 j).append h).perm (List.Perm.swap _ _ _)
  · exact (v.weak.2 j).of_append (h.perm (List.Perm.swap _ _ _))

theorem isHessian_entry : IsHessian v H ↔ ∀ i j, HasWeakDeriv volume ⊤ [axis i]
    (entry ℂ j (gradientL v)) (entry ℂ j (entry _ i H)) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have h₁ := entry_ae j (gradientL v)
  have h₂ : entry ℂ j (entry _ i H) =ᵐ[volume] fun x => H x i j := by
    filter_upwards [entry_ae j (entry _ i H),entry_ae i H] with x hx hy
    rw [hx,hy]
  exact ⟨fun h => h.congr (ae_restrict_of_ae h₁.symm) (ae_restrict_of_ae h₂.symm),
    fun h => h.congr (ae_restrict_of_ae h₁) (ae_restrict_of_ae h₂)⟩

theorem IsHessian.zero : IsHessian 0 0 := by
  refine isHessian_entry.mpr fun i j => ?_
  simp only [map_zero]
  refine (HasWeakDeriv.congr (f := fun _ => 0) (g := fun _ => 0) ⟨locallyIntegrableOn_const _,
    locallyIntegrableOn_const _,fun φ => by simp⟩ ?_ ?_) <;>
  exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _).symm

theorem IsHessian.add (h : IsHessian v H) (h' : IsHessian v' H') : IsHessian (v + v') (H + H') := by
  refine isHessian_entry.mpr fun i j => ?_
  simp only [map_add]
  exact ((isHessian_entry.mp h i j).add (isHessian_entry.mp h' i j)).congr
    (ae_restrict_of_ae (Lp.coeFn_add _ _).symm) (ae_restrict_of_ae (Lp.coeFn_add _ _).symm)

theorem IsHessian.smul (h : IsHessian v H) (c : ℂ) : IsHessian (c • v) (c • H) := by
  refine isHessian_entry.mpr fun i j => ?_
  simp only [map_smul]
  exact ((isHessian_entry.mp h i j).postcomp (ContinuousLinearMap.lsmul ℝ ℂ c)).congr
    (ae_restrict_of_ae (Lp.coeFn_smul _ _).symm) (ae_restrict_of_ae (Lp.coeFn_smul _ _).symm)

/-- The Hessian of a class is unique. -/
theorem IsHessian.unique (h : IsHessian v H) (h' : IsHessian v H') : H = H' := by
  refine Lp.ext ?_
  have hu (i j : Fin 3) := (h i j).unique (h' i j)
  simp only [Opens.coe_top,Measure.restrict_univ] at hu
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)] with x hx
  exact PiLp.ext fun i => PiLp.ext fun j => hx i j

theorem isClosed_hessian : IsClosed {z : HomOne × Hessians | IsHessian z.1 z.2} := by
  simp only [isHessian_entry,setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact (isClosed_weak [axis i]).preimage (((entry ℂ j).continuous.comp
    (gradientL.continuous.comp continuous_fst)).prodMk ((entry ℂ j).continuous.comp
      ((entry _ i).continuous.comp continuous_snd)))

end Hessian

section Graph

/-- The closed subspace of triples `(D²v,(w,ηv))`. -/
def graphSpace (η : ℝ) : Submodule ℂ (WithLp 1 (Hessians × WithLp 1 (HomOne × HomOne))) where
  carrier := {z | IsHessian z.snd.snd ((η:ℂ) • z.fst)}
  zero_mem' := by
    change IsHessian 0 ((η:ℂ) • (0 : Hessians))
    rw [smul_zero]
    exact .zero
  add_mem' {a b} ha hb := by
    change IsHessian _ ((η:ℂ) • (a.fst + b.fst))
    rw [smul_add]
    exact IsHessian.add ha hb
  smul_mem' c a ha := by
    change IsHessian _ ((η:ℂ) • c • a.fst)
    rw [smul_comm]
    exact IsHessian.smul ha c

/-- `E_*` with weight `0 < η ≤ 1`, the pairs in `Ḣ¹ × Ḣ¹` with `D²v ∈ L²`. -/
abbrev Graph (η : Ioc (0:ℝ) 1) := ↥(graphSpace η)

theorem isClosed_graph (η : ℝ) :
    IsClosed (graphSpace η : Set (WithLp 1 (Hessians × WithLp 1 (HomOne × HomOne)))) := by
  have h₁ := WithLp.continuous_fst 1 Hessians (WithLp 1 (HomOne × HomOne))
  have h₂ := WithLp.continuous_snd 1 Hessians (WithLp 1 (HomOne × HomOne))
  exact isClosed_hessian.preimage (((WithLp.continuous_snd 1 HomOne HomOne).comp h₂).prodMk
    (h₁.const_smul (η:ℂ)))

/-- `E_*` is a Banach space. -/
instance (η : Ioc (0:ℝ) 1) : CompleteSpace (Graph η) :=
  (isClosed_graph η).completeSpace_coe

namespace Graph

variable {η : Ioc (0:ℝ) 1}

theorem weight_ne : ((η:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr η.2.1.ne'

/-- The position `v`. -/
def position : Graph η →L[ℂ] HomOne := ((η:ℝ):ℂ)⁻¹ • (WithLp.sndL 1 ℂ HomOne HomOne).comp
  ((WithLp.sndL 1 ℂ Hessians (WithLp 1 (HomOne × HomOne))).comp (graphSpace η).subtypeL)

/-- The velocity `w`. -/
def velocity : Graph η →L[ℂ] HomOne := (WithLp.fstL 1 ℂ HomOne HomOne).comp
  ((WithLp.sndL 1 ℂ Hessians (WithLp 1 (HomOne × HomOne))).comp (graphSpace η).subtypeL)

/-- The array `D²v`. -/
def hessian : Graph η →L[ℂ] Hessians :=
  (WithLp.fstL 1 ℂ Hessians (WithLp 1 (HomOne × HomOne))).comp (graphSpace η).subtypeL

theorem isHessian (u : Graph η) : IsHessian (position u) (hessian u) := by
  have h := IsHessian.smul u.2 ((η:ℝ):ℂ)⁻¹
  rwa [smul_smul,inv_mul_cancel₀ weight_ne,one_smul] at h

/-- The norm `‖D²v‖₂ + ‖D_xw‖₂ + η‖D_xv‖₂`. -/
theorem norm_eq (u : Graph η) : ‖u‖ =
    ‖hessian u‖ + ‖(velocity u).gradient‖ + η * ‖(position u).gradient‖ := by
  have h : ‖(u : WithLp 1 (Hessians × WithLp 1 (HomOne × HomOne))).snd.snd‖ = η * ‖position u‖ := by
    change _ = (η:ℝ) *
      ‖((η:ℝ):ℂ)⁻¹ • (u : WithLp 1 (Hessians × WithLp 1 (HomOne × HomOne))).snd.snd‖
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg η.2.1.le,
      mul_inv_cancel_left₀ η.2.1.ne']
  rw [Submodule.coe_norm,WithLp.prod_norm_eq_of_L1,WithLp.prod_norm_eq_of_L1,h,add_assoc]
  rfl

/-- The element with given pair and Hessian. -/
def mk (v w : HomOne) (H : Hessians) (h : IsHessian v H) : Graph η :=
  ⟨WithLp.toLp 1 (H,WithLp.toLp 1 (w,((η:ℝ):ℂ) • v)),h.smul _⟩

section
variable (v w : HomOne) (H : Hessians) (h : IsHessian v H)

theorem position_mk : position (mk v w H h : Graph η) = v := by
  change ((η:ℝ):ℂ)⁻¹ • ((η:ℝ):ℂ) • v = v
  rw [smul_smul,inv_mul_cancel₀ weight_ne,one_smul]

theorem velocity_mk : velocity (mk v w H h : Graph η) = w := rfl

theorem hessian_mk : hessian (mk v w H h : Graph η) = H := rfl

end

/-- An element is determined by its pair. -/
theorem ext {u u' : Graph η} (h₁ : position u = position u') (h₂ : velocity u = velocity u') :
    u = u' := by
  have h₃ : hessian u = hessian u' := (isHessian u).unique (h₁ ▸ isHessian u')
  have h := norm_eq (u - u')
  simp only [map_sub,h₁,h₂,h₃,sub_self,norm_zero,DotH1.norm_gradient,mul_zero,add_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h)

/-- `E_*` is the set of pairs `(v,w)` in `Ḣ¹ × Ḣ¹` whose first component has `D²v ∈ L²`. -/
theorem exists_iff (v w : HomOne) : (∃ u : Graph η, position u = v ∧ velocity u = w) ↔
    ∃ H : Hessians, ∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] v.value fun x => H x i j := by
  constructor
  · rintro ⟨u,rfl,-⟩
    exact ⟨_,isHessian_iff.mp (isHessian u)⟩
  · rintro ⟨H,h⟩
    exact ⟨mk v w H (isHessian_iff.mpr h),position_mk _ _ _ _,rfl⟩

end Graph

end Graph

section Intersection

/-- The pairs in both spaces, with the sum of the norms of `E₀` and `E_*`. -/
def interSpace (η : Ioc (0:ℝ) 1) : Submodule ℂ (WithLp 1 (Energy × Graph η)) where
  carrier := {z | z.fst.fst = Graph.position z.snd ∧
    (z.fst.snd : Domain 3 → ℂ) =ᵐ[volume] (valueL (Graph.velocity z.snd) : Domain 3 → ℂ)}
  zero_mem' := by
    refine ⟨by simp,?_⟩
    simp only [WithLp.zero_fst,WithLp.zero_snd,map_zero]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1,hb.1],?_⟩
    simp only [WithLp.add_fst,WithLp.add_snd,map_add]
    exact (Lp.coeFn_add _ _).trans ((ha.2.add hb.2).trans (Lp.coeFn_add _ _).symm)
  smul_mem' c a ha := by
    refine ⟨by simp [ha.1],?_⟩
    simp only [WithLp.smul_fst,WithLp.smul_snd,map_smul]
    exact (Lp.coeFn_smul _ _).trans ((ha.2.const_smul c).trans (Lp.coeFn_smul _ _).symm)

/-- `E₀ ∩ E_*` with the sum norm. -/
abbrev Inter (η : Ioc (0:ℝ) 1) := ↥(interSpace η)

/-- The norm of the intersection is the sum of the two norms. -/
theorem inter_norm {η : Ioc (0:ℝ) 1} (u : Inter η) : ‖u‖ = ‖u.1.fst‖ + ‖u.1.snd‖ :=
  (Submodule.coe_norm u).trans (WithLp.prod_norm_eq_of_L1 _)

theorem isClosed_inter (η : Ioc (0:ℝ) 1) :
    IsClosed (interSpace η : Set (WithLp 1 (Energy × Graph η))) := by
  have h₁ := WithLp.continuous_fst 1 Energy (Graph η)
  have h₂ := WithLp.continuous_snd 1 Energy (Graph η)
  refine IsClosed.inter (isClosed_eq ((WithLp.continuous_fst 1 HomOne (Square ℂ)).comp h₁)
    (Graph.position.continuous.comp h₂)) ?_
  exact isClosed_same.preimage (((WithLp.continuous_snd 1 HomOne (Square ℂ)).comp h₁).prodMk
    (valueL.continuous.comp (Graph.velocity.continuous.comp h₂)))

/-- The intersection is a Banach space. -/
instance (η : Ioc (0:ℝ) 1) : CompleteSpace (Inter η) := (isClosed_inter η).completeSpace_coe

end Intersection

end Curvature.Restart.Completed
