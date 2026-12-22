import Curvature.Optical.CutRestriction.Tensor

/-!
# Simultaneous coordinates and the restricted connection

For `st:ff098-1:restriction`, retain the same product representative,
adapted slice chart and simultaneous inverse. The same projection and
tensor restriction lemmas then apply in both optical models. At a cap
the ambient connection can equivalently be computed by the original
within derivative on the closed slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas CutAmbient CutLevel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : Box E} {χ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "Z" => ℝ × E

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (t : I) {v : ℝ} (p : (f.cutLevel t).level v)

theorem simultaneous :
    ∃ (A : (f.cutLevel t).ChartAt) (D : Box E) (B : (f.cutLevel t).Coordinates D),
      f.InBox t A.chart D ∧ (t.val,A.chart p.val) ∈ B.chart.source ∧
        Nonempty ((f.cutLevel t).Realization t A D (f.cutLift t p)) := by
  obtain ⟨A,D,hx,hy,h,H⟩ := f.cut_patch t p
  obtain ⟨B,hB⟩ := H.coordinates hy
  exact ⟨A,D,B,h,hB,⟨realization p hx hy h H⟩⟩

end Negative

namespace ClosedData

variable {a c t v : ℝ} (d : ClosedData a c E M) (ht : t ∈ Icc a c)
    (p : (d.cutLevel ht).level v)

theorem simultaneous :
    ∃ (A : (d.cutLevel ht).ChartAt) (D : Box E) (B : (d.cutLevel ht).Coordinates D),
      d.InBox A.chart D ∧ (t,A.chart p.val) ∈ B.chart.source ∧
        Nonempty ((d.cutLevel ht).Realization t A D (d.cutLift ht p)) := by
  obtain ⟨A,D,hx,hy,h,H⟩ := d.cut_patch ht p
  obtain ⟨B,hB⟩ := H.coordinates hy
  exact ⟨A,D,B,h,hB,⟨realization p hx hy h H⟩⟩

omit [FiniteDimensional ℝ E] in
theorem in_box_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y G : (ℝ × E) → F} {W : Set (ℝ × E)} {z : ℝ × E}
    (ho : IsOpen W) (hz : z ∈ cylinder a c E ∩ W)
    (hG : ContDiffOn ℝ ∞ G W) (he : EqOn G Y (cylinder a c E ∩ W))
    (hlt : a < c) : fderivWithin ℝ Y (cylinder a c E) z = fderiv ℝ G z := by
  have H : G =ᶠ[𝓝[cylinder a c E] z] Y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz.2)]
      with y h₁ h₂ using he ⟨h₁,h₂⟩
  rw [← H.fderivWithin_eq (he hz)]
  exact fderivWithin_eq_fderiv (unique hlt _ hz.1)
    ((hG.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp))

theorem projected_connection {A : (d.cutLevel ht).ChartAt}
    (hx : p.val ∈ A.chart.source) (hy : A.chart p.val ∈ D.Y)
    (h : d.InBox A.chart D) (H : (d.cutLevel ht).Patch t A D)
    {W : Set ((d.cutLevel ht).level v)} (ho : IsOpen W) (hp : p ∈ W)
    {Y : (d.cutLevel ht).TangentField v} (hY : (d.cutLevel ht).Smooth Y W)
    {F : (ℝ × E) → (ℝ × E)}
    (hd : Coarea.ExtendsAt ∞ (cylinder a c E) (t,A.chart p.val) F)
    (he : (d.cutLevel ht).Extends t A p Y F) (X : (d.cutLevel ht).TangentField v) :
    let z := (t,A.chart p.val)
    let L := d.cutLiftIn ht p A.smooth hx
    d.projIn A.chart z (d.covIn A.chart F z (L.e (X p)).val) =
      (L.e ((d.cutLevel ht).connection X Y p)).val := by
  let R := realizationIn p hx hy h H
  let C := d.cutLevel ht
  obtain ⟨G,U,hu,hz,hG,hg⟩ := hd
  have he' : C.Extends t A p Y G := by
    unfold CutLevel.Extends at he ⊢
    have hm : C.insert t v (C.cutChart v A p p) ∈ U := by rw [R.center]; exact hz
    filter_upwards [he,(C.insert_smooth t v).continuous.continuousAt.preimage_mem_nhds
      (hu.mem_nhds hm)] with y h₁ h₂ using (hg ⟨mem ht,h₂⟩).trans h₁
  have h₀ : (t,A.chart p.val) ∈ cylinder a c E ∩ U := ⟨mem ht,hz⟩
  have h₁ : (t,A.chart p.val) ∈ cylinder a c E ∩ D.W := ⟨mem ht,H.time,hy⟩
  have ha := R.projected_connection ho hp hY
    ((hG.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)) he' X
  dsimp only at ha ⊢
  rw [covIn_apply,in_box_deriv hu h₀ hG hg d.lt,← h.christoffel_eq h₁,← hg h₀]
  exact ha

end ClosedData
end Curvature.Optical
