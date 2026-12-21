import Curvature.Registration.Family.Member.Flux
import Curvature.Registration.Family.Energy
import Curvature.Regional.Norms.Basic

/-!
# All ambient components of the curvature jets

Item (3) of `jet:setting`. The adapted orthonormal frame identifies
the observer metric with the Euclidean square sum in all slots.
The first curvature slot follows the ordered derivative slots.
Smoothness through both caps uses a single metric representative
and the four frame representatives.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitSlab

open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

private theorem multilinear_entry {k : ℕ} {U : Set E₄}
    (T : E₄ → E₄ [×k]→L[ℝ] ℝ) (Y : Fin k → E₄ → E₄)
    (ht : ContDiffOn ℝ ∞ T U) (hy : ∀ i, ContDiffOn ℝ ∞ (Y i) U) :
    ContDiffOn ℝ ∞ (fun x => T x (fun i => Y i x)) U := by
  induction k with
  | zero =>
    let v : Fin 0 → E₄ := Fin.elim0
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E₄) ℝ v).contDiff.comp_contDiffOn
      ht).congr fun x _ => congrArg (T x) (Subsingleton.elim _ _)
  | succ k ih =>
    let L : (E₄ [×(k + 1)]→L[ℝ] ℝ) →L[ℝ] E₄ →L[ℝ] (E₄ [×k]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E₄)
        ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hh := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E₄ [×(k+1)]→L[ℝ] ℝ)
      (F := E₄ →L[ℝ] (E₄ [×k]→L[ℝ] ℝ)) L).comp_contDiffOn ht
    have hc : ContDiffOn ℝ ∞ (fun x => (T x).curryLeft (Y 0 x)) U :=
      hh.clm_apply (hy 0)
    refine (ih _ (Fin.tail Y) hc (fun i => hy i.succ)).congr ?_
    intro x _
    rw [ContinuousMultilinearMap.curryLeft_apply]
    apply congrArg (T x)
    funext j
    cases j using Fin.cases <;> simp [Fin.tail]

variable (R : UnitSlab true) (q : ℕ)

abbrev W := R.C.metric.jetTensor q

def w (j : Fin (4+q) → Slot) (p : R.M) :=
  R.C.metric.jet q p (fun k => R.C.e (j k) p)

theorem w_component (p : R.M) (j : Fin (4+q) → Slot) :
    Tensor.components (R.C.frame p) 0 (4+q) (R.W q p) (Fin.elim0,j) = R.w q j p := by
  letI := tangent_finite A p
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,W,
    SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  rfl

theorem w_length (p : R.M) :
    ScalarRegion.arrayLength (fun j => R.w q j p) = Regional.length R (R.W q) p := by
  rw [Regional.length_eq]
  simp_rw [R.w_component]
  rfl

theorem w_smooth (j : Fin (4+q) → Slot) : SmoothScalar A (R.w q j) := by
  intro p a hp
  obtain ⟨G,U,hG⟩ := R.C.metric.toSmoothMetric.local_extension p a hp
  choose Y V hY using fun i : Slot => R.C.smooth i p a hp
  let D := U ∩ ⋂ i, V i
  have hd : IsOpen D := hG.metric.isOpen.inter (isOpen_iInter_of_finite fun i => (hY i).isOpen)
  have hm : extChartAt A a p ∈ D := ⟨hG.mem,mem_iInter.mpr fun i => (hY i).mem⟩
  have hy (i : Slot) : ContDiffOn ℝ ∞ (Y i) D :=
    (hY i).smooth.mono fun _ hx => mem_iInter.mp hx.2 i
  refine ⟨fun x => Chart.curvatureJet G q x (fun i => Y (j i) x),D,hd,hm,
    multilinear_entry _ _ ((hG.metric.smooth_curvatureJet q).mono inter_subset_left)
      (fun i => hy (j i)),fun x hx hu => ?_⟩
  rw [w,R.C.metric.jet_on R.C.atlas hG q hx hu.1]
  exact congrArg (Chart.curvatureJet G q _) (funext fun i =>
    (hY (j i)).eval hx (mem_iInter.mp hu.2 (j i)))

theorem w_near (D : Set R.M) : ScalarRegion.SmoothNear A D (R.w q) :=
  ⟨univ,isOpen_univ,subset_univ _,fun j p _ => R.w_smooth q j p⟩

def align {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ} (h : m = n)
    (F : Tensor V 0 m) : Tensor V 0 n := h ▸ F

theorem align_component {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ} (h : m = n)
    (b : Basis Slot ℝ V) (F : Tensor V 0 m) (j : Fin n → Slot) :
    Tensor.components b 0 n (align h F) (Fin.elim0,j) =
      Tensor.components b 0 m F (Fin.elim0,j ∘ Fin.cast h) := by
  subst n
  rfl

/-- Slot q follows the q initial derivative slots. -/
def firstCurvature (q : ℕ) : Fin ((3+q)+1) := ⟨q,by omega⟩

def insertL (P : UnitPhase R) (θ : Sphere) (p : R.M) :=
  Tensor.insert (firstCurvature q) (P.L θ p) (align (Nat.succ_add 3 q) (R.W q p))

theorem insertL_component (P : UnitPhase R) (θ : Sphere) (p : R.M) (j : Fin (3+q) → Slot) :
    Tensor.components (R.C.frame p) 0 (3+q) (R.insertL q P θ p) (Fin.elim0,j) =
      ∑ i, (R.C.frame p).dualBasis i (P.L θ p) *
        R.w q (((firstCurvature q).insertNth (α := fun _ => Slot) i j) ∘
          Fin.cast (Nat.succ_add 3 q)) p := by
  rw [insertL,Tensor.insert_components]
  simp_rw [align_component,R.w_component]

end Curvature.Registration.UnitSlab
