import Curvature.Einstein.Filled
import Curvature.Einstein.CanonicalSlab.Data
import Curvature.Einstein.CanonicalWave

/-!
# Initial forms on a filled open slab

In Step 1 of Theorem 132.29, use the actual interval of the
restricted packet when reading its canonical normal derivative.
The sign is the one in the original definition of the second form.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Einstein (point HasData)
open Einstein.Iteration (openSlab)
open Einstein.CanonicalData (pairing patch g₀ g₁ secondForm)

theorem initial_forms {G : Einstein.X → Einstein.Sym 4} {h k : Einstein.ConstraintFields.Field}
    {T : ℝ} (ht : 0 < T) (hp : Einstein.ConstraintFields.Patch univ h k)
    (hs : ContDiffOn ℝ ∞ G (openSlab T))
    (hd : HasData (openSlab T) G (g₀ h) (g₁ h k)) :
    (∀ x v w, pairing (G (point 0 x)) (point 0 v) (point 0 w) = v.ofLp ⬝ᵥ h x *ᵥ w.ofLp) ∧
      secondForm (openSlab T) G = k := by
  let J : Time.Domain := {
    carrier := Ioo (-T) T
    connected := ordConnected_Ioo
    proper := ⟨0,⟨by linarith,by linarith⟩,T/2,⟨by linarith,by linarith⟩,by linarith⟩ }
  have hz : (0:ℝ) ∈ J.carrier := ⟨neg_neg_of_pos ht,ht⟩
  have he : patch J univ = openSlab T := by
    rw [patch,preimage_univ,inter_univ]
    rfl
  rw [← he] at hd hs ⊢
  have h₀ := Einstein.CanonicalSlab.canonicalPatch hp
  exact ⟨fun x => h₀.induced hz hd (mem_univ x),
    funext fun x => h₀.secondForm_initial hz (hs.of_le (by simp)) hd (mem_univ x)⟩

end Curvature.WaveAtlas
