import Curvature.Einstein.LocalWave.Reduction.Correction

/-!
# Consequences of the five first-order rows

Use the positive spatial block only to cancel the matrix in the three
gradient rows. The resulting mixed derivative equality combines the
two time-space terms of the contraction in the velocity row.

See `st:einstein-b:local-linear`.
-/

open Filter Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.LocalWave

open Sobolev (axis Domain)
open Frozen (State component)
open Wave (Eucl Operator Point)

variable {V : X → State 4} {x : X}

private theorem cancel_block {M : Mat 3} (hp : M.PosDef) {v w : Fin 3 → X}
    (h : ∀ i, (∑ j, M i j • v j) - (∑ j, M i j • w j) = 0) : ∀ j, v j = w j := by
  intro j
  ext k
  have he : M.mulVec (fun i => v i k) = M.mulVec (fun i => w i k) := by
    funext i
    rw [← Frozen.matAct_apply M v, ← Frozen.matAct_apply M w]
    exact congrArg (fun z : X => z k) (sub_eq_zero.mp (h i))
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hp.isUnit he) j

theorem row_equations {z : Sym 4} (hp : (spatial z.val⁻¹).PosDef) {F : X}
    (hV : DifferentiableAt ℝ V x)
    (he : Frozen.firstOrder z.val (V x) (fun a => Dₐ a V x) = Frozen.source F) :
    Dₐ 0 (Z V) x = W V 0 x ∧
    (∀ j : Fin 3, Dₐ 0 (W V j.succ) x = Dₐ j.succ (W V 0) x) ∧
    Frozen.contraction z.val (fun a b => Dₐ a (W V b) x) = F := by
  have hp₁ (a : Fin 4) : Dₐ a (Z V) x = component 0 (Dₐ a V x) := by
    change fderiv ℝ (component 0 ∘ V) x (axis a) = _
    rw [((component 0).hasFDerivAt.comp x hV.hasFDerivAt).fderiv]
    rfl
  have hp₂ (a k : Fin 4) : Dₐ a (W V k) x = component k.succ (Dₐ a V x) := by
    change fderiv ℝ (component k.succ ∘ V) x (axis a) = _
    rw [((component k.succ).hasFDerivAt.comp x hV.hasFDerivAt).fderiv]
    rfl
  let D (a b : Fin 4) := Dₐ a (W V b) x
  have he₀ : Frozen.pack (Z V x) (W V 0 x) (fun j => W V j.succ x) = V x :=
    Frozen.pack_eta _
  have he₁ : (fun a => Frozen.pack (Dₐ a (Z V) x) (D a 0) (fun j => D a j.succ)) =
      (fun a => Dₐ a V x) := by
    funext a
    simp only [D,hp₁,hp₂]
    exact Frozen.pack_eta _
  have hs := Frozen.rows_iff (Einstein.symm z) (Z V x) (W V 0 x)
    (fun j => W V j.succ x) (fun a => Dₐ a (Z V) x)
    (fun a => D a 0) (fun a j => D a j.succ) F
  rw [he₀,he₁] at hs
  obtain ⟨h₁,h₂,h₃⟩ := hs.mp he
  have hD : ∀ j : Fin 3, D 0 j.succ = D j.succ 0 :=
    cancel_block hp (v := fun j => D 0 j.succ) (w := fun j => D j.succ 0) h₃
  refine ⟨sub_eq_zero.mp h₁,hD,?_⟩
  change Frozen.contraction z.val D = F
  rw [Frozen.contraction_split (Einstein.symm z) D hD]
  rw [neg_smul,sub_eq_add_neg,← neg_add] at h₂
  exact neg_injective h₂

/-- After identifying the four rows W as derivatives, the contraction
is exactly the four component equations in the chosen coordinates. -/
theorem wave_of_rows {D : Set X} (ho : IsOpen D) (hs : ContDiffOn ℝ ∞ V D)
    (hW : ∀ y ∈ D, ∀ k, Dₐ k (Z V) y = W V k y)
    (g : X → Sym 4) (hx : x ∈ D)
    (he : Frozen.contraction (g x).val (fun a b => Dₐ a (W V b) x) = correction g x (V x))
    (μ : Fin 4) : scalarWave g (fun y => Z V y μ) x = 0 := by
  let P : X →L[ℝ] ℝ := EuclideanSpace.proj μ
  have hz : ContDiffOn ℝ ∞ (Z V) D := (component 0).contDiff.comp_contDiffOn hs
  have hm (k : Fin 4) (y : X) (hy : y ∈ D) :
      fderiv ℝ (fun z => Z V z μ) y (axis k) = P (W V k y) := by
    have dh := (hz.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (P ∘ Z V) y (axis k) = _
    rw [(P.hasFDerivAt.comp y dh.hasFDerivAt).fderiv, ← hW y hy k]
    rfl
  have h₂ (a b) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => Z V z μ) y (axis b)) x (axis a) =
        P (Dₐ a (W V b) x) := by
    have hw : ContDiffOn ℝ ∞ (W V b) D := (component b.succ).contDiff.comp_contDiffOn hs
    have heq : (fun y => fderiv ℝ (fun z => Z V z μ) y (axis b)) =ᶠ[𝓝 x] P ∘ W V b :=
      (ho.eventually_mem hx).mono (hm b)
    have dh := (hw.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    rw [heq.fderiv_eq, (P.hasFDerivAt.comp x dh.hasFDerivAt).fderiv]
    rfl
  have hh := congrArg (fun z : X => z μ) he
  simp only [Frozen.contraction,Frozen.sum_apply,PiLp.smul_apply,smul_eq_mul,correction_apply] at hh
  simp only [scalarWave,hm _ x hx,h₂,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hh

end Curvature.Einstein.LocalWave
