# PhyslibAlpha

This page sets out what PhyslibAlpha is for, what it accepts and what it doesn't.

## Contents

1. [PhyslibAlpha is the staging ground for Physlib](#staging-ground)
2. [Integrate with the library, don't move a project in](#integrate-dont-import)
3. [Expect a one-look review](#one-look-review)
4. [Run the handbook alignment skill on agent-written code](#handbook-alignment)
5. [Take an active role in moving your work into Physlib](#move-into-physlib)

<a id="staging-ground"></a>

## 1. PhyslibAlpha is the staging ground for Physlib

PhyslibAlpha is where code is refactored and improved rapidly before it moves into Physlib. It is a place to test, plan and explore ways of formalizing physics collaboratively, and to find out which definitions, results and approaches work well enough to be added to Physlib. It should remain a connected corpus that follows the best practices learned from Physlib and builds on Physlib's existing definitions. Contributions are accepted when they fit with the existing library and clearly work towards this purpose.

<a id="integrate-dont-import"></a>

## 2. Integrate with the library, don't move a project in

PhyslibAlpha does not accept code dumps: standalone projects built elsewhere and then moved into PhyslibAlpha wholesale. Doing so loses one of the main benefits of PhyslibAlpha, a connected library where results are not reproduced by several people. Code written with the help of AI is fine, as long as it is integrated with the project. However, if you are giving no input to the AI other than a simple direction to formalize, you should not submit to PhyslibAlpha. Other parts of this handbook describe what integration looks like in practice.

<a id="one-look-review"></a>

## 3. Expect a one-look review

PRs to PhyslibAlpha go through a one-look review. The reviewer asks whether the content fits the purpose of PhyslibAlpha, and whether it could realistically be improved and moved into Physlib. If the answer is no, the PR is closed without an explicit reason.

<a id="handbook-alignment"></a>

## 4. Run the handbook alignment skill on agent-written code

If you use an agent to write code, you must run the `/handbook-alignment` skill on it afterwards. This checks the code against this handbook, so that it reaches the highest quality possible before review.

<a id="move-into-physlib"></a>

## 5. Take an active role in moving your work into Physlib

Having a PR merged into PhyslibAlpha is not the end of the process. Authors are expected to take an active role in improving their work and moving it into Physlib, rather than leaving this for others to do. Work which is not being actively upstreamed may be deleted without notice.
