import Curvature.Optical.Negative.Incoming.Trace

/-!
# Trace and shear of the incoming commutator

Lemma 75.43 (`st:fd109-2:incoming-parts`). The projected derivative
preserves symmetry by the product rule on two local test fields.
The mixed curvature contributes only a pure trace and a skew part.
The two-dimensional product identity removes the product of the
two trace-free symmetric forms.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem B_chi_symm (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.B f.chi p) x y =
      bilinear (f.screen.derivative b f.B f.chi p) y x := by
  letI := tangent_finite A p
  obtain ⟨W,ho,hw,X,Y,hp',hX,hY,hx,hy⟩ := f.screen.local_pair hp x y
  have he : (fun q => value (f.chi q) ![X q,Y q]) =ᶠ[𝓝 p]
      (fun q => value (f.chi q) ![Y q,X q]) := by
    filter_upwards [ho.eventually_mem hp'] with q hq
    letI := tangent_finite A q
    rw [value_two, value_two]
    exact f.phase.chi_symm (hw hq) ⟨_,hX.2 q hq⟩ ⟨_,hY.2 q hq⟩
  have hd : act f.B (fun q => value (f.chi q) ![X q,Y q]) p =
      act f.B (fun q => value (f.chi q) ![Y q,X q]) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.B p)
  let dx : (f.screen.fibre p).plane :=
    ⟨f.screen.vectorDerivative f.B X p, (f.screen.validAt hp).proj_mem _⟩
  let dy : (f.screen.fibre p).plane :=
    ⟨f.screen.vectorDerivative f.B Y p, (f.screen.validAt hp).proj_mem _⟩
  rw [← hx, ← hy, f.screen.derivative_two hp' (f.phase.isForm_chi b) hX hY,
    f.screen.derivative_two hp' (f.phase.isForm_chi b) hY hX, hd, hx, hy,
    f.phase.chi_symm hp dx y, f.phase.chi_symm hp x dy, add_comm]

theorem incomingProduct_symm (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.incomingProduct p) x y + bilinear (f.incomingProduct p) y x =
      f.tauBar p * bilinear (f.chi p) x y + f.tau p * bilinear (f.chiBar p) x y +
        (f.screen.pair f.chi f.chiBar p - f.tauBar p * f.tau p) * (f.screen.fibre p).gamma x y := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  let P := (f.screen.fibre p).plane
  let r (F : Tensor (TangentSpace A p) 0 2) : LinearMap.BilinForm ℝ P :=
    (bilinear F).compl₁₂ P.subtype P.subtype
  let M := r (f.incomingProduct p)
  have heq : M + M.flip = f.tauBar p • r (f.chi p) + f.tau p • r (f.chiBar p) +
      (f.screen.pair f.chi f.chiBar p - f.tauBar p * f.tau p) • (f.screen.fibre p).gamma := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    change bilinear (f.incomingProduct p) (e i) (e j) + bilinear (f.incomingProduct p) (e j) (e i) =
      f.tauBar p * bilinear (f.chi p) (e i) (e j) + f.tau p * bilinear (f.chiBar p) (e i) (e j) +
      (f.screen.pair f.chi f.chiBar p - f.tauBar p * f.tau p) * (f.screen.fibre p).gamma (e i) (e j)
    rw [incomingProduct, f.screen.orderedProduct_sum hp _ _ he, f.screen.orderedProduct_sum hp _ _ he,
      (f.traces hp he).1, (f.traces hp he).2, f.screen.pair_sum hp he, he i j]
    exact TwoScreen.symmetric_product (fun i j => bilinear (f.chiBar p) (e i) (e j))
      (fun i j => bilinear (f.chi p) (e i) (e j))
      (fun i j => f.chiBar_symm hp (e i) (e j)) (fun i j => f.phase.chi_symm hp (e i) (e j)) i j
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

def torsionSource := f.torsionGradient b + f.torsionSquare

theorem isForm_torsionSource : f.screen.IsForm b (f.torsionSource b) :=
  (f.isForm_torsionGradient b).add (f.isForm_torsionSquare b)

theorem isForm_chiBarHat : f.screen.IsForm b f.chiBarHat :=
  f.screen.isForm_traceFree (f.isForm_chiBar b).1

theorem incoming_shear_apply (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.B f.chiHat p) x y =
      f.nu p * bilinear (f.chiHat p) x y - f.tauBar p / 2 * bilinear (f.chiHat p) x y -
      f.tau p / 2 * bilinear (f.chiBarHat p) x y +
      2 * bilinear (f.screen.stf (f.torsionSource b) p) x y := by
  letI := tangent_finite A p
  have h₁ := f.incoming_apply b hp x y
  have h₂ := f.incoming_apply b hp y x
  rw [f.B_chi_symm b hp y x, f.phase.chi_symm hp y x] at h₂
  have hs (x y : (f.screen.fibre p).plane) :
      bilinear (f.torsionSource b p) x y =
        bilinear (f.torsionGradient b p) x y + bilinear (f.torsionSquare p) x y := by
    simp only [torsionSource, Pi.add_apply, bilinear_apply, value, map_add]
  have hτ : f.screen.trace (f.screen.derivative b f.B f.chi) p = act f.B f.tau p :=
    (f.screen.act_trace (f.phase.isForm_chi b) hp f.B).symm
  have ht : f.screen.trace (f.torsionSource b) p = f.divZeta b p + f.screen.normSq f.zeta p :=
    f.torsion_trace b hp
  change bilinear (f.screen.derivative b f.B (f.screen.traceFree f.chi) p) x y = _
  rw [f.screen.derivative_traceFree (f.phase.isForm_chi b) hp, f.screen.traceFree_apply f.dimension_four,
    hτ, f.B_tau b hp, f.chiHat_apply hp, chiBarHat, f.screen.traceFree_apply f.dimension_four,
    show f.screen.trace f.chiBar p = f.tauBar p from rfl, f.screen.stf_apply hp f.dimension_four,
    ht, hs, hs]
  linarith only [h₁,h₂,f.incomingProduct_symm hp x y,f.incomingCurvature_symm hp x y]

theorem incoming_shear (hp : p ∈ O) :
    f.screen.derivative b f.B f.chiHat p =
      f.nu p • f.chiHat p - (f.tauBar p / 2) • f.chiHat p -
        (f.tau p / 2) • f.chiBarHat p + (2 : ℝ) • f.screen.stf (f.torsionSource b) p := by
  letI := tangent_finite A p
  have hD := f.screen.isForm_derivative f.phase.smooth_Lbar (f.phase.isForm_chiHat b)
  apply Optical.ext
  intro v
  have h := f.incoming_shear_apply b hp ((f.screen.validAt hp).project (v 0))
    ((f.screen.validAt hp).project (v 1))
  rw [Screen.Valid.project_coe, Screen.Valid.project_coe,
    f.screen.two_project hD hp, f.screen.two_project (f.phase.isForm_chiHat b) hp,
    f.screen.two_project (f.isForm_chiBarHat b) hp,
    f.screen.two_project (f.screen.isForm_stf (f.isForm_torsionSource b)) hp] at h
  simp only [value, map_add, map_sub, map_smul, smul_eq_mul]
  simp only [← value_two] at h
  exact h

end Curvature.Optical.Negative
