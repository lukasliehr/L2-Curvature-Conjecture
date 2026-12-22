import Curvature.Optical.Bootstrap.Prefix.Fields

/-!
# Local extensions on the singleton interval

For the degenerate alternative in `st:fd112-2:prefix`, all ambient
derivatives below are ordinary differentials of the specified germs.
The field equations constrain the cap only. In particular a time
differential is never taken within a singleton.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open NormalFoliation (grad spatialD time)
open Chart (Form Lin)

structure Patch where
  D : Set Event
  isOpen : IsOpen D
  n : Event → ℝ
  g : Event → Form Space
  U : Event → ℝ
  lapse : ContDiffOn ℝ ∞ n D
  metric : ContDiffOn ℝ ∞ g D
  phase : ContDiffOn ℝ ∞ U D

namespace Patch

variable (A : Patch)

def G (p : Event) := ClosedData.productForm (A.n p) (A.g p)
def T (p : Event) : Event := ((A.n p)⁻¹,0)
def TU (p : Event) := (A.n p)⁻¹ * fderiv ℝ A.U p (time Space)
def b (p : Event) := -(A.TU p)⁻¹
def N (p : Event) := A.b p • grad A.g A.U p
def V (p : Event) : Event := (0,A.N p)
def L := A.T + A.V
def B := A.T - A.V
def k := NormalFoliation.k A.n A.G
def delta (p : Event) := A.k p (A.N p) (A.N p)
def q (p : Event) := spatialD (Real.log ∘ A.n) p (A.N p)
def nu := A.delta + A.q
def defect := A.delta - A.q

def proj (p : Event) : Lin Event Event :=
  let R := ContinuousLinearMap.smulRightL ℝ Event Event
  ContinuousLinearMap.id ℝ _ + R (A.G p (A.T p)) (A.T p) - R (A.G p (A.V p)) (A.V p)

def chi (p : Event) : Form Event :=
  let DL := fderiv ℝ A.L p + (Chart.christoffel A.G p).flip (A.L p)
  (A.G p).bilinearComp (DL.comp (A.proj p)) (A.proj p)

def tau (p : Event) := Chart.traceL ((A.G p).inverse.comp (A.chi p))
def mass (p : Event) := fderiv ℝ A.tau p (A.B p) - A.nu p * A.tau p

def gradientLength (f : Event → ℝ) (p : Event) :=
  √(A.g p (grad A.g f p) (grad A.g f p))

structure DataAt (p : Event) : Prop where
  member : p ∈ A.D
  lapse : A.n p ∈ Icc (1/2:ℝ) 1
  symmetric : ∀ u v, A.g p u v = A.g p v u
  positive : ∀ v, v ≠ 0 → 0 < A.g p v v
  vacuum : Chart.ricci A.G p = 0
  maximal : NormalFoliation.mean A.g A.k p = 0
  regular : 0 < A.gradientLength A.U p
  optical : A.TU p = -A.gradientLength A.U p

variable {A} {p : Event} (H : A.DataAt p)

theorem DataAt.positive_n (H : A.DataAt p) : 0 < A.n p :=
  lt_of_lt_of_le (by norm_num) H.lapse.1

theorem DataAt.invertible (H : A.DataAt p) : (A.g p).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v huv
  by_contra hn
  have hh := H.positive (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub (A.g p),huv,sub_self,zero_apply] at hh
  exact lt_irrefl _ hh

def dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Form E} (h : g.IsInvertible) : E ≃ₗ[ℝ] Dual ℝ E :=
  g.toBilinForm.toDual (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (by
    intro x hx
    apply h.injective
    ext y
    rw [map_zero,zero_apply]
    exact hx y))

def DataAt.flat (H : A.DataAt p) := dual (ClosedData.productForm_invertible H.positive_n H.positive)

def DataAt.hessianLength (H : A.DataAt p) :=
  Tensor.metricNorm (dual H.invertible)
    (Tensor.ofBilinear (NormalFoliation.hessian A.g A.n p).toBilinForm)

theorem DataAt.negative (H : A.DataAt p) : A.TU p < 0 :=
  H.optical.trans_lt (neg_neg_of_pos H.regular)

theorem DataAt.phase_tangent (H : A.DataAt p) :
    fderiv ℝ A.U p (A.n p • A.L p) = 0 := by
  have h₀ : A.T p = (A.n p)⁻¹ • time Space := by simp [T,time]
  have h₁ : fderiv ℝ A.U p (A.T p) = A.TU p := by rw [h₀,map_smul]; rfl
  have h₂ : fderiv ℝ A.U p (A.V p) = A.b p * (A.gradientLength A.U p)^2 := by
    change spatialD A.U p (A.b p • grad A.g A.U p) = _
    rw [map_smul,smul_eq_mul,gradientLength,Real.sq_sqrt]
    · rw [show A.g p (grad A.g A.U p) = spatialD A.U p from
        H.invertible.self_apply_inverse _]
    · by_cases hv : grad A.g A.U p = 0
      · simp [hv]
      exact (H.positive _ hv).le
  rw [map_smul,L,Pi.add_apply,map_add,h₁,h₂,b,H.optical,inv_neg,neg_neg]
  simp only [smul_eq_mul]
  have hh := H.regular.ne'
  field_simp
  ring

theorem DataAt.velocity_smooth (H : A.DataAt p) :
    ContDiffAt ℝ ∞ (fun w => A.n w • A.N w) p := by
  have hp := A.isOpen.mem_nhds H.member
  have hn := A.lapse.contDiffAt hp
  have hg := A.metric.contDiffAt hp
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ A.U) p :=
    (A.phase.fderiv_of_isOpen A.isOpen (by simp)).contDiffAt hp
  have hi : ContDiffAt ℝ ∞ (fun w => (A.g w).inverse) p := by
    apply ContDiffAt.comp (g := ContinuousLinearMap.inverse) p _ hg
    obtain ⟨e,he⟩ := H.invertible
    rw [← he]
    exact contDiffAt_map_inverse e
  have ht : ContDiffAt ℝ ∞ A.TU p :=
    (hn.inv H.positive_n.ne').mul (hf.clm_apply contDiffAt_const)
  exact hn.smul ((ht.inv H.negative.ne).neg.smul (hi.clm_apply (hf.clm_comp contDiffAt_const)))

end Patch

/-- Agreement up to the orders used by the Ricci tensor and the
incoming derivative of expansion. -/
def JetEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u v : Event → E) (p : Event) : Prop :=
  ∀ r ≤ m, iteratedFDeriv ℝ r u p = iteratedFDeriv ℝ r v p

theorem JetEq.value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u v : Event → E} {p : Event} (h : JetEq m u v p) : u p = v p := by
  simpa only [iteratedFDeriv_zero_apply] using
    congrArg (fun f => f (0 : Fin 0 → Event)) (h 0 (Nat.zero_le _))

theorem JetEq.first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u v : Event → E} {p : Event} (h : JetEq m u v p) (hm : 1 ≤ m) :
    fderiv ℝ u p = fderiv ℝ v p := by
  apply ContinuousLinearMap.ext
  intro w
  simpa only [iteratedFDeriv_one_apply] using
    congrArg (fun f => f (fun _ => w)) (h 1 hm)

end Curvature.Optical.Bootstrap
