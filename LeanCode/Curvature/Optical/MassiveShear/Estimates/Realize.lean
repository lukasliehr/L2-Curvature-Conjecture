import Curvature.Optical.Buffer.Assembly.Sectors
import Curvature.Optical.MassiveShear.Estimates.Statement

/-!
# From the localized family to the shear estimates and the angular assembly

For `st:fd115-2:massive`. The estimates of a localized family are read in the angle-independent
frame of the buffer. For tensors which vanish on the observer field in every slot the length in
this frame is the full length of the slab, also for differences at two angles. The faces and the
volume are carried by the closed slab, so the norms are those of `st:fd115-2:shear-estimates`.
They give the hypothesis on the remainder in the assembly `st:a19-angular-assembly:main`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Buffer (SliceFrame Step)
open PhaseSlab (face slabVolume)

section Length

variable {S : ℝ} {G : Geometry S} (F : SliceFrame G.slab) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
    {r : ℕ} {T : (ℝ × Space) [×r]→L[ℝ] ℝ}
include hp

/-- For tensors which vanish on the observer field in every slot the length in the spatial frame
is the length of the slab. -/
theorem spatialLength_size (hT : ∀ (w : Fin r → ℝ × Space) i, w i = G.slab.T p → T w = 0) :
    spatialLength F p T = PhaseSlab.size G.slab p T := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame G.slab hp ho
  refine (sq_eq_sq₀ (frameLength_nonneg _ _) (PhaseSlab.size_nonneg _ _)).mp ?_
  change frameLength (fun i => ((0:ℝ),F.E i p)) T ^ 2 = _
  rw [PhaseSlab.size_sq G.slab hp hb,frameLength_sq]
  refine Finset.sum_of_injOn (fun (I : Fin r → Fin 3) i => (I i).succ) (fun I _ I' _ h =>
    funext fun i => Fin.succ_injective _ (congrFun h i)) (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) (fun I _ hI => ?_) fun I _ => ?_
  · obtain ⟨i,hi⟩ : ∃ i, I i = 0 := by
      by_contra! h
      exact hI ⟨fun i => (I i).pred (h i),Finset.mem_coe.mpr (Finset.mem_univ _),
        funext fun i => Fin.succ_pred _ _⟩
    rw [hT _ i ((congrArg b hi).trans h₀),norm_zero,zero_pow two_ne_zero]
  · rw [Real.norm_eq_abs,sq_abs]
    refine congrArg (fun w => T w ^ 2) (funext fun i => ?_)
    rw [hs,hc]
    rfl

omit hp in
/-- Screen tensors vanish on the observer field in every slot. -/
theorem screen_zero (hp : p.1 ∈ Icc 0 S) {θ : Sphere}
    (hT : AngularGeometry.pull (G.phase.proj p θ) T = T) (w : Fin r → ℝ × Space) (i : Fin r)
    (hi : w i = G.slab.T p) : T w = 0 := by
  rw [← hT,pull_apply]
  refine T.map_coord_zero i ?_
  rw [hi]
  exact (G.phase.laws hp (mem_univ θ)).proj_T

end Length

namespace Localized

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step} {S h η Λ A I₀ C R Cₑ : ℝ}
    (L : Localized T prof φ S h η Λ A I₀ C R Cₑ) {r : ℕ}
    {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}

private theorem strip_measurable : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) :=
  measurableSet_Icc.prod .univ

section Norms

variable (hF : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
    spatialLength L.frame p (F p) = PhaseSlab.size L.slab p (F p))
include hF

/-- The own-face norms over all times are the norms on the faces of the buffer. -/
theorem own_eq (α : Sphere) (q : ℝ≥0∞) : L.own (Icc 0 S) α q F =
    L.comparison.base.ownNorm q α fun p => ‖PhaseSlab.size L.slab p (F p)‖ₑ := by
  refine iSup_congr fun v => ?_
  have h := L.comparison.base.face_mem v α
  rw [show face L.phase v α = face L.comparison.base.phase v α from rfl,
    Measure.restrict_eq_self_of_ae_mem h]
  exact eLpNorm_congr_ae (h.mono fun p hp => congrArg (‖·‖ₑ) (hF p hp.1))

/-- The volume norms over all times are the norms on the slab. -/
theorem bulk_eq (q : ℝ≥0∞) : L.bulk (Icc 0 S) q F =
    eLpNorm (fun p => PhaseSlab.size L.slab p (F p)) q (slabVolume L.slab) := by
  have h : ∀ᵐ p ∂slabVolume L.slab, p ∈ Icc 0 S ×ˢ (univ : Set Space) :=
    (PhaseSlab.slabVolume_carrier (D := L.slab)).mono fun p hp => ⟨hp,mem_univ _⟩
  rw [bulk,Measure.restrict_eq_self_of_ae_mem h]
  exact (eLpNorm_congr_ae (h.mono fun p hp => congrArg (‖·‖ₑ) (hF p hp.1))).trans
    (eLpNorm_enorm _)

end Norms

/-- The estimates of a localized family in its own norms give the estimates of the split on the
buffer slab, with the larger constant. -/
theorem shearBounds {C₁ C₂ C₀ : ℝ} (h₁ : C₁ ≤ C₀) (h₂ : C₂ ≤ C₀)
    (hb : ∀ α, L.supremum (Icc 0 S) L.bounded + L.own (Icc 0 S) α 2 (fun p => L.bounded p α) +
      L.own (Icc 0 S) α 6 (fun p => L.bounded p α) ≤ ENNReal.ofReal (C₁*η))
    (hr : ∀ α, L.own (Icc 0 S) α 2 (fun p => L.rest p α) +
      L.own (Icc 0 S) α 6 (fun p => L.rest p α) + L.bulk (Icc 0 S) 6 (fun p => L.rest p α) ≤
        ENNReal.ofReal (C₁*η))
    (hd : ∀ q, q = 4 ∨ q = 6 → ∀ α σ, L.bulk (Icc 0 S) q (fun p => L.rest p α - L.rest p σ) ≤
      ENNReal.ofReal (C₂*η*‖(α : Space) - σ‖)) :
    L.comparison.base.ShearBounds (φ.cut R 1) L.U η C₀ L.Z := by
  have h₀ := L.size.1
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ h₀)
  have hz {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (α : Sphere) := L.screen hp α
  have hB (α : Sphere) (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
      spatialLength L.frame p (L.bounded p α) = PhaseSlab.size L.slab p (L.bounded p α) :=
    spatialLength_size L.frame hp (screen_zero hp (hz hp α).1)
  have hR (α : Sphere) (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
      spatialLength L.frame p (L.rest p α) = PhaseSlab.size L.slab p (L.rest p α) :=
    spatialLength_size L.frame hp (screen_zero hp (hz hp α).2)
  have hD (α σ : Sphere) (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
      spatialLength L.frame p (L.rest p α - L.rest p σ) =
        PhaseSlab.size L.slab p (L.rest p α - L.rest p σ) :=
    spatialLength_size L.frame hp fun w i hi => by
      rw [sub_apply,screen_zero hp (hz hp α).2 w i hi,
        screen_zero hp (hz hp σ).2 w i hi,sub_zero]
  have hs : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ σ, ‖PhaseSlab.size L.slab p
      (L.bounded p σ)‖ₑ) ≤ L.supremum (Icc 0 S) L.bounded := by
    refine iSup₂_le fun p hp => iSup_le fun σ => ?_
    rw [← hB σ p hp.1]
    exact le_iSup₂_of_le p.1 hp.1 (le_iSup_of_le p.2 (le_iSup
      (fun σ => L.hilbert (fun p => L.bounded p σ) (p.1,p.2)) σ))
  refine ⟨.congr (G := L.toGeometry) (G' := L.comparison.base.geometry) rfl L.split.shearSplit,
    fun α => ?_,fun α => ?_,fun α => ?_,fun α => ?_,fun q hq α σ => ?_⟩
  · refine le_trans (add_le_add (add_le_add hs ?_) ?_) ((hb α).trans hc)
    · exact (L.own_eq (hB α) α 2).ge
    · exact (L.own_eq (hB α) α 6).ge
  · exact (L.own_eq (hR α) α 2).ge.trans
      ((le_self_add.trans le_self_add).trans ((hr α).trans hc))
  · exact (L.own_eq (hR α) α 6).ge.trans
      ((le_add_self.trans le_self_add).trans ((hr α).trans hc))
  · exact (L.bulk_eq (hR α) 6).ge.trans (le_add_self.trans ((hr α).trans hc))
  · exact (L.bulk_eq (hD α σ) q).ge.trans ((hd q hq α σ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ h₀) (norm_nonneg _))))

end Localized
end Curvature.Optical.MassiveShear

namespace Curvature.Optical.Buffer.AngularPrefix

open Angular (Sphere Space)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀} {S h η C : ℝ}
    {D : AngularPrefix P S h η}

/-- The shear estimates on the buffer of an angular prefix give the hypothesis on the remainder in
the angular assembly. -/
theorem residual_of_shear (H : D.buffer.toBufferSlab.ShearEstimates P.ι η C) : D.Residual C := by
  obtain ⟨hC,U,Z,h⟩ := H
  obtain ⟨α,hα⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space))).mpr zero_le_one
  refine Residual.of_split hC.le (D.buffer.innerShear P.ι U) (D.buffer.restShear P.ι U)
    (fun p _ θ => D.buffer.innerShear_add_restShear P.ι U p θ) ?_
    (h.rest_increment 4 (.inl rfl))
  refine le_trans (iSup₂_mono fun p _ => iSup_mono fun θ => ?_)
    ((le_self_add.trans le_self_add).trans (h.inner ⟨α,hα⟩))
  exact (Real.enorm_of_nonneg (PhaseSlab.size_nonneg _ _)).ge

end Curvature.Optical.Buffer.AngularPrefix
