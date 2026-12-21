import Curvature.Connection.Buffer.Jets
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The Banach space of bounded classical spatial jets

Definition 39.6 and Lemma 39.7 (`st:fm042-1:buffer-spaces`,
`st:fm042-1:coordinate-calculus`). A jet belongs to the closed graph
when each coordinate line derivative is the indicated next slot.
The continuous partial derivative criterion recovers classical Cʳ
regularity, so the top spatial slots need only be continuous.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X Index JetIndex degree)
open Mixed (derivs unitIndex)
open Sobolev (axis)

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def advance (α : JetIndex r) (ha : degree α.val < r) (i : Fin 3) : JetIndex r :=
  ⟨α.val + unitIndex i,Weighted.mem_indices.mpr ((Weighted.degree_step _ _).trans_le ha)⟩

def Cb (r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (Tuple r (X →ᵇ E)) where
  carrier := {u | ∀ (α : JetIndex r) (ha : degree α.val < r) (i : Fin 3) (x : X) (t : ℝ),
    HasDerivAt (fun s : ℝ => u α (x + s • axis i))
      (u (advance α ha i) (x + t • axis i)) t}
  zero_mem' := fun _ _ _ _ t => hasDerivAt_const t (0 : E)
  add_mem' := fun hu hv α ha i x t => (hu α ha i x t).add (hv α ha i x t)
  smul_mem' := fun c _ hu α ha i x t => (hu α ha i x t).const_smul c

namespace Cb

theorem closed (r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (Cb r E : Set (Tuple r (X →ᵇ E))) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv α ha i x t
  let γ := fun s : ℝ => x + s • axis i
  have ht (β : JetIndex r) : TendstoUniformly (fun n => ⇑(u n β) ∘ γ) (⇑(v β) ∘ γ) atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (((project (E := X →ᵇ E) β).continuous.tendsto v).comp hv)).comp γ
  exact hasDerivAt_of_tendstoUniformly (ht (advance α ha i))
    (Eventually.of_forall fun n => hu n α ha i x) (ht α).tendsto_at t

instance complete [CompleteSpace E] : CompleteSpace (Cb r E) :=
  (closed r E).isComplete.completeSpace_coe

def read (α : JetIndex r) : Cb r E →L[ℝ] (X →ᵇ E) :=
  (project α).comp (Cb r E).subtypeL

def field (u : Cb r E) : X → E := u.val (zero r)

theorem norm_eq (u : Cb r E) : ‖u‖ = ∑ α, ‖read α u‖ :=
  PiLp.norm_eq_of_L1 u.val

theorem norm_le (u : Cb r E) (x : X) : ‖field u x‖ ≤ ‖u‖ :=
  ((u.val (zero r)).norm_coe_le_norm x).trans (PiLp.norm_apply_le _ _)

theorem differential (u : Cb r E) (α : JetIndex r) (ha : degree α.val < r) :
    Differentiable ℝ (u.val α) ∧
    fderiv ℝ (u.val α) = fun x =>
      ∑ i, (EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight (u.val (advance α ha i) x) := by
  have h := Optical.coordinate_partials (f := ⇑(u.val α))
    (A := fun i => ⇑(u.val (advance α ha i))) isOpen_univ
    (fun _ => (u.val _).continuous.continuousOn)
    (fun i y _ => by simpa only [zero_smul,add_zero] using! u.property α ha i y 0)
  refine ⟨(contDiffOn_univ.mp h.1).differentiable one_ne_zero,?_⟩
  funext x
  ext1 v
  rw [h.2 _ (mem_univ x), sum_apply]
  rfl

theorem regular_read (u : Cb r E) (α : JetIndex r) (k : ℕ) (h : k + degree α.val ≤ r) :
    ContDiff ℝ k (u.val α) := by
  induction k generalizing α with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using (u.val α).continuous
  | succ k ih =>
    have ha : degree α.val < r := by omega
    obtain ⟨hd,he⟩ := differential u α ha
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,he]
    refine ⟨hd,by simp,ContDiff.sum fun i _ => ?_⟩
    exact ((ContinuousLinearMap.smulRightL ℝ X E) (EuclideanSpace.proj i)).contDiff.comp
      (ih (advance α ha i) (by
        change k + degree (α.val + unitIndex i) ≤ r
        rw [Weighted.degree_step]
        omega))

theorem regular (u : Cb r E) : ContDiff ℝ r (field u) :=
  regular_read u (zero r) r (by simp [zero,degree])

theorem represents (u : Cb r E) (α : JetIndex r) :
    ⇑(read α u) = derivs axis α.val (field u) := by
  obtain ⟨α,hα⟩ := α
  change ⇑(u.val ⟨α,hα⟩) = derivs axis α (field u)
  induction α using Mixed.index_induction with
  | base => rw [Mixed.derivs_zero]; rfl
  | step α i ih =>
    have h : degree α < r := (Weighted.degree_step _ _).symm.trans_le
      (Weighted.mem_indices.mp hα)
    let β : JetIndex r := ⟨α,Weighted.mem_indices.mpr h.le⟩
    funext x
    rw [step (regular u) h,← ih β.property,(differential u β h).2,sum_apply]
    change u.val (advance β h i) x = ∑ j, axis i j • u.val (advance β h j) x
    simp [axis]

theorem ext {u v : Cb r E} (h : field u = field v) : u = v := by
  apply Subtype.ext
  apply PiLp.ext
  intro α
  apply BoundedContinuousFunction.ext
  intro x
  change read α u x = read α v x
  rw [represents,h,represents]

theorem mem {u : Tuple r (X →ᵇ E)} {f : X → E} (hf : ContDiff ℝ r f)
    (he : ∀ α, ⇑(u α) = derivs axis α.val f) : u ∈ Cb r E := by
  intro α ha i x t
  rw [he,he]
  have hl : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  rw [show (advance α ha i).val = α.val + unitIndex i from rfl,step hf ha]
  exact (diff hf ha _).hasFDerivAt.comp_hasDerivAt t hl

theorem exists_iff (r : ℕ) (f : X → E) :
    (∃ u : Cb r E, field u = f) ↔ ContDiff ℝ r f ∧
      ∀ α : JetIndex r, ∃ M : ℝ, ∀ x, ‖derivs axis α.val f x‖ ≤ M := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨regular u,fun α => ⟨‖u.val α‖,fun x => ?_⟩⟩
    rw [← represents u]
    exact (u.val α).norm_coe_le_norm x
  · rintro ⟨hf,h⟩
    choose M hM using h
    let u : Tuple r (X →ᵇ E) := WithLp.toLp 1 fun α =>
      BoundedContinuousFunction.ofNormedAddCommGroup (derivs axis α.val f)
        (Buffer.regular (k := 0) hf
          (by simpa using Weighted.mem_indices.mp α.property)).continuous (M α) (hM α)
    refine ⟨⟨u,mem hf (fun _ => rfl)⟩,?_⟩
    exact Mixed.derivs_zero axis f

end Cb
end Curvature.Connection.Buffer
